"""
nfat_diagnose.py
External System Structural Diagnostic Tool grounded in No Form Action Theory (NFAT, Version 12)

Theoretical anchors:
  - §3.3.2.3 : Fixed-frame role assignment, non-bypassable mediator, six-fold closure
  - §3.3.3.2 : Static 8-type I/D/M dominance classification
  - Ch. 6.5  : Dead-system triviality exclusion (v_sys ≈ 0)
  - Ch. 7.2  : Directed K_3 six-edge network, A_3 oriented 3-cycles (C+, C-),
               and S_3 chiral duality pairs

Zero external dependencies (Python standard library only). Common commands:
  1. Run self-tests and four built-in domain demos:
       python nfat_diagnose.py
  2. Diagnose a custom JSON system model and emit a Mermaid diagram:
       python nfat_diagnose.py --input my_system.json --mermaid
  3. Heuristically screen free text into a draft model (Layer 3 aid only):
       python nfat_diagnose.py --text "Only focused on rules and execution drive, with no user feedback or retrospective, rigid process." --dump-json --mermaid
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import math
import re
import sys
from typing import Any


# =============================================================================
# 1. Canonical K_3 Edges, A_3 Cycles, and S_3 Chiral Pairs (§7.2.4.3)
# =============================================================================

@dataclass(frozen=True)
class EdgeSpec:
    edge_id: str
    src: str
    dst: str
    mediator: str
    label: str
    meaning: str
    repair_hint: str


EDGE_SPECS: dict[str, EdgeSpec] = {
    "E1": EdgeSpec(
        "E1", "I", "M", "D",
        "Enactment",
        "Boundaries/rules (I) manifest as real outcomes (M) through active execution/inference (D).",
        "Strengthen executable pathways, clear ownership, or prototyping so rules do not stall on paper.",
    ),
    "E2": EdgeSpec(
        "E2", "I", "D", "M",
        "Meaning-Driven Agency",
        "Boundaries/rules (I) awaken internalized motivation (D) through visible value/feedback (M).",
        "Make the concrete value and real-world impact protected by rules visible to prevent blind compliance.",
    ),
    "E3": EdgeSpec(
        "E3", "D", "M", "I",
        "Bounded Output",
        "Execution/iteration (D) yields trustworthy outcomes (M) through standards/guardrails (I).",
        "Attach hard validation gates, quality standards, or safety guardrails before outputs reach users.",
    ),
    "E4": EdgeSpec(
        "E4", "D", "I", "M",
        "Codified Learning",
        "Practical execution (D) updates rules/architecture (I) through observable outcomes (M).",
        "Institutionalize evidence-backed postmortems, ADRs, or regression suites that write lessons back into I.",
    ),
    "E5": EdgeSpec(
        "E5", "M", "I", "D",
        "Feedback Abstraction",
        "Phenomena/feedback (M) distill into concepts/safeguards (I) through analysis/root-cause work (D).",
        "Allocate dedicated analytical bandwidth to abstract recurring pain points or counterexamples into durable rules.",
    ),
    "E6": EdgeSpec(
        "E6", "M", "D", "I",
        "Bounded Response",
        "Signals/needs (M) trigger disciplined action (D) through prioritization/scoping boundaries (I).",
        "Place triage criteria and priority filters at the intake edge to prevent panic firefighting.",
    ),
}

EDGE_ORDER: tuple[str, ...] = ("E1", "E2", "E3", "E4", "E5", "E6")

# A_3 ⊂ S_3: two oriented 3-cycles (matching §7.2.4.3)
C_PLUS: tuple[str, ...] = ("E1", "E6", "E4")   # Delivery-response-codification cycle: I→M, M→D, D→I
C_MINUS: tuple[str, ...] = ("E2", "E3", "E5")  # Sensemaking-boundedness-abstraction cycle: I→D, D→M, M→I

# S_3 \ A_3: three chiral arc-inversion pairs
CHIRAL_PAIRS: tuple[tuple[str, str, str], ...] = (
    ("(I M)", "E1", "E5"),  # Top-down enactment vs. bottom-up abstraction
    ("(I D)", "E2", "E4"),  # Meaning-driven agency vs. codified learning
    ("(D M)", "E3", "E6"),  # Bounded output vs. bounded response
)

SEVERED_THRESHOLD = 0.25
WEAK_THRESHOLD = 0.55
INTACT_NODE_SANITY = 0.30
CHIRAL_ASYM_THRESHOLD = 0.40


# =============================================================================
# 2. System Model Data Structures
# =============================================================================

def _clamp01(value: float, name: str) -> float:
    if not (0.0 <= value <= 1.0):
        raise ValueError(f"{name} must be in [0.0, 1.0]; received: {value}")
    return float(value)


@dataclass
class EdgeState:
    strength: float          # 0.0 to 1.0: effective strength of this directed transition
    bypassed: bool = False   # True if src jumps directly to dst bypassing the required mediator
    evidence: str = ""       # Empirical basis / observation

    def __post_init__(self) -> None:
        self.strength = _clamp01(self.strength, "EdgeState.strength")

    def effective_strength(self) -> float:
        """If the required mediator is bypassed, the valid mediated edge strength is 0."""
        return 0.0 if self.bypassed else self.strength

    def status(self) -> str:
        if self.bypassed:
            return "BYPASSED"
        if self.strength < SEVERED_THRESHOLD:
            return "SEVERED"
        if self.strength < WEAK_THRESHOLD:
            return "WEAK"
        return "INTACT"


@dataclass
class SystemModel:
    name: str
    domain: str
    frame: str                                # Fixed analytical frame (§3.3.2.3 Criterion 1)
    role_map: dict[str, str]                  # {"I": "...", "D": "...", "M": "...", "e": "..."}
    nodes: dict[str, float]                   # {"I": 0..1, "D": 0..1, "M": 0..1, "e": 0..1}
    edges: dict[str, EdgeState]               # E1..E6
    external_band_aids: list[str] = field(default_factory=list)  # Recruited 4th external patches
    frame_shifts_noted: bool = False          # Flag if frame shifted mid-analysis
    notes: str = ""

    def __post_init__(self) -> None:
        for k in ("I", "D", "M", "e"):
            if k not in self.nodes:
                raise ValueError(f"Missing node score: {k}")
            self.nodes[k] = _clamp01(self.nodes[k], f"nodes[{k}]")
        for eid in EDGE_ORDER:
            if eid not in self.edges:
                raise ValueError(f"Missing edge definition: {eid}")

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SystemModel:
        edges = {
            eid: EdgeState(
                strength=float(ed["strength"]),
                bypassed=bool(ed.get("bypassed", False)),
                evidence=str(ed.get("evidence", "")),
            )
            for eid, ed in data["edges"].items()
        }
        return cls(
            name=str(data["name"]),
            domain=str(data.get("domain", "General System")),
            frame=str(data.get("frame", "")),
            role_map=dict(data.get("role_map", {})),
            nodes={k: float(v) for k, v in data["nodes"].items()},
            edges=edges,
            external_band_aids=list(data.get("external_band_aids", [])),
            frame_shifts_noted=bool(data.get("frame_shifts_noted", False)),
            notes=str(data.get("notes", "")),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "domain": self.domain,
            "frame": self.frame,
            "role_map": self.role_map,
            "nodes": self.nodes,
            "edges": {
                eid: {
                    "strength": self.edges[eid].strength,
                    "bypassed": self.edges[eid].bypassed,
                    "evidence": self.edges[eid].evidence,
                }
                for eid in EDGE_ORDER
            },
            "external_band_aids": self.external_band_aids,
            "frame_shifts_noted": self.frame_shifts_noted,
            "notes": self.notes,
        }


# =============================================================================
# 3. Diagnostic Engine: Criteria, A_3/S_3 Metrics, Pathologies, Repair Plan
# =============================================================================

@dataclass
class Pathology:
    code: str
    severity: str   # "CRITICAL" | "HIGH" | "MEDIUM"
    title: str
    detail: str


@dataclass
class DiagnosticReport:
    model: SystemModel
    static_profile: str
    node_balance: float
    mean_closure: float
    bottleneck_closure: float
    c_plus_min: float
    c_plus_mean: float
    c_minus_min: float
    c_minus_mean: float
    chiral_gaps: dict[str, float]
    criteria_passed: dict[str, tuple[bool, str]]
    pathologies: list[Pathology]
    consistency_warnings: list[str]
    repair_plan: list[str]


def _vertex_balance(i_val: float, d_val: float, m_val: float) -> float:
    """Normalized Shannon entropy across I/D/M (0 = extreme dominance, 1 = perfect balance)."""
    total = i_val + d_val + m_val
    if total <= 1e-12:
        return 0.0
    entropy = 0.0
    for x in (i_val, d_val, m_val):
        p = x / total
        if p > 1e-12:
            entropy -= p * math.log(p)
    return entropy / math.log(3.0)


def _static_profile(i_val: float, d_val: float, m_val: float) -> str:
    """Static 8-type dominance classification (§3.3.3.2)."""
    def tag(val: float, name: str) -> str:
        return f"Strong {name}" if val >= WEAK_THRESHOLD else f"Weak {name}"
    return f"{tag(m_val, 'M')} · {tag(i_val, 'I')} · {tag(d_val, 'D')}"


def diagnose(model: SystemModel) -> DiagnosticReport:
    i_v, d_v, m_v, e_v = (
        model.nodes["I"], model.nodes["D"], model.nodes["M"], model.nodes["e"]
    )
    eff = {eid: model.edges[eid].effective_strength() for eid in EDGE_ORDER}
    statuses = {eid: model.edges[eid].status() for eid in EDGE_ORDER}

    node_balance = _vertex_balance(i_v, d_v, m_v)
    mean_closure = sum(eff.values()) / 6.0
    bottleneck_closure = min(eff.values())

    c_plus_vals = [eff[e] for e in C_PLUS]
    c_minus_vals = [eff[e] for e in C_MINUS]
    c_plus_min, c_plus_mean = min(c_plus_vals), sum(c_plus_vals) / 3.0
    c_minus_min, c_minus_mean = min(c_minus_vals), sum(c_minus_vals) / 3.0

    chiral_gaps = {
        pair_name: abs(eff[e_a] - eff[e_b])
        for pair_name, e_a, e_b in CHIRAL_PAIRS
    }

    # --- Three structural criteria (§3.3.2.3) ---
    c1_ok = bool(model.frame.strip()) and not model.frame_shifts_noted
    c1_msg = (
        "Single fixed frame maintained with no mid-analysis role drift."
        if c1_ok
        else ("Missing explicit fixed frame description." if not model.frame.strip() else "Mid-analysis frame/role drift flagged.")
    )

    bypassed_ids = [eid for eid in EDGE_ORDER if model.edges[eid].bypassed]
    c2_ok = len(bypassed_ids) == 0
    c2_msg = (
        "All six pathways respect their required mediator with no illegal shortcuts."
        if c2_ok
        else f"Mediator bypass detected on: {', '.join(bypassed_ids)}."
    )

    weak_or_broken = [eid for eid in EDGE_ORDER if statuses[eid] != "INTACT"]
    c3_ok = (len(weak_or_broken) == 0) and (len(model.external_band_aids) == 0)
    if c3_ok:
        c3_msg = "All six pathways are intact without external fourth-party patches."
    else:
        parts = []
        if weak_or_broken:
            unmet = ", ".join(f"{e}({statuses[e]})" for e in weak_or_broken)
            parts.append(f"Unmet edges: {unmet}")
        if model.external_band_aids:
            parts.append(f"External patches recruited: {', '.join(model.external_band_aids)}")
        c3_msg = "; ".join(parts)

    criteria_passed = {
        "Criterion 1: Fixed Frame & Role Assignment": (c1_ok, c1_msg),
        "Criterion 2: Non-Bypassable Mediator": (c2_ok, c2_msg),
        "Criterion 3: Six-Fold Role-Invariant Closure": (c3_ok, c3_msg),
    }

    # --- Pathology detection ---
    pathologies: list[Pathology] = []

    if i_v < 0.20 and d_v < 0.20 and m_v < 0.20:
        pathologies.append(Pathology(
            "DEAD_SYSTEM", "CRITICAL",
            "Dead-System Degeneracy (Ch. 6.5 v_sys ≈ 0 trap)",
            "All three poles (I, D, M) have collapsed near zero; the system is inert or non-viable.",
        ))

    if i_v >= 0.65 and d_v >= 0.65 and (m_v < 0.45 or eff["E1"] < 0.35 or eff["E4"] < 0.35):
        pathologies.append(Pathology(
            "BUREAUCRATIC_RIGORISM", "CRITICAL",
            "Closed Formalism / Bureaucratic Rigorism (strong I+D severed from M)",
            "Rules and execution reinforce each other while real-world outcomes fail to govern decisions or revise rules.",
        ))

    if d_v >= 0.65 and (i_v < 0.40 or eff["E3"] < 0.35):
        pathologies.append(Pathology(
            "UNANCHORED_DRIFT", "CRITICAL",
            "Unanchored Drift / Runaway Iteration (strong D lacking I boundaries)",
            "High execution/generation velocity outruns validation and guardrails, breeding noise, risk, or hallucination.",
        ))

    if m_v >= 0.60 and d_v >= 0.60 and (i_v < 0.40 or eff["E6"] < 0.35):
        pathologies.append(Pathology(
            "REACTIVE_THRASHING", "HIGH",
            "Reactive Thrashing / Opportunism (M floods D without I filtering)",
            "Short-term signals or complaints trigger immediate reactions with no scoping or priority boundary.",
        ))

    if i_v >= 0.65 and d_v < 0.40 and m_v < 0.40:
        pathologies.append(Pathology(
            "DOGMATIC_FORMALISM", "HIGH",
            "Dogmatic Formalism / Frozen Spec (isolated I)",
            "Elaborate rules exist on paper without sustained execution or tangible manifested outcomes.",
        ))

    if i_v >= 0.65 and m_v >= 0.65 and d_v < 0.30 and eff["E1"] < 0.30:
        pathologies.append(Pathology(
            "REIFYING_COLLAPSE", "HIGH",
            "Reifying Collapse (D suppressed to force I ≡ M)",
            "Contingent roles are disguised as fixed essence, erasing active choice and transformative agency.",
        ))
    elif i_v >= 0.60 and m_v >= 0.60 and d_v < 0.40:
        pathologies.append(Pathology(
            "ANALYSIS_PARALYSIS", "HIGH",
            "Analysis Paralysis / Inert Critique (missing D)",
            "Boundaries are clear and phenomena are well observed, yet no execution engine drives change.",
        ))

    if m_v >= 0.65 and i_v < 0.40 and d_v < 0.40:
        pathologies.append(Pathology(
            "PASSIVE_OVERLOAD", "MEDIUM",
            "Passive Overload / Telemetry Flood (isolated M)",
            "Raw data, dashboards, or pain points pile up with neither structural abstraction nor remedial action.",
        ))

    if bypassed_ids:
        pathologies.append(Pathology(
            "MEDIATOR_BYPASS", "CRITICAL",
            f"Mediator Bypass Violation ({', '.join(bypassed_ids)})",
            "Direct jumps skip the required mediating action, violating §3.3.2.3 Criterion 2 (pseudo-closure).",
        ))

    if model.external_band_aids:
        pathologies.append(Pathology(
            "EXTERNAL_BAND_AID", "HIGH",
            "External Fourth-Party Patch Dependency",
            f"Stability currently relies on {', '.join(model.external_band_aids)} outside the I/D/M closure.",
        ))

    if e_v < 0.30:
        pathologies.append(Pathology(
            "CLOSED_GROUND", "HIGH",
            "Depleted Open Ground e (premises immune to revision)",
            "Insufficient zero-determinacy openness to question axioms or absorb anomalies, inviting lock-in.",
        ))

    for pair_name, e_a, e_b in CHIRAL_PAIRS:
        gap = chiral_gaps[pair_name]
        if gap >= CHIRAL_ASYM_THRESHOLD:
            strong_e, weak_e = (e_a, e_b) if eff[e_a] > eff[e_b] else (e_b, e_a)
            s_spec, w_spec = EDGE_SPECS[strong_e], EDGE_SPECS[weak_e]
            pathologies.append(Pathology(
                f"CHIRAL_ASYM_{e_a}_{e_b}", "MEDIUM",
                f"Chiral Pair {pair_name} Asymmetry (gap {gap:.2f})",
                f"{strong_e} ({s_spec.label}={eff[strong_e]:.2f}) overwhelms "
                f"{weak_e} ({w_spec.label}={eff[weak_e]:.2f}), producing one-sided dominance.",
            ))

    # --- Node-edge consistency sanity checks (flags inflated edge scores) ---
    consistency_warnings: list[str] = []
    for eid in EDGE_ORDER:
        spec = EDGE_SPECS[eid]
        edge = model.edges[eid]
        weakest_node = min(
            ((k, model.nodes[k]) for k in (spec.src, spec.mediator, spec.dst)),
            key=lambda kv: kv[1],
        )
        if not edge.bypassed and edge.strength >= 0.60 and weakest_node[1] < INTACT_NODE_SANITY:
            consistency_warnings.append(
                f"Edge {eid} ({spec.label}) claims strength {edge.strength:.2f}, yet key pole "
                f"{weakest_node[0]} is only {weakest_node[1]:.2f}; check for inflated scoring or role drift."
            )

    # --- Prioritized repair plan (weakest effective edges first) ---
    repair_plan: list[str] = []
    ordered_edges = sorted(EDGE_ORDER, key=lambda eid: (eff[eid], model.edges[eid].strength))
    for eid in ordered_edges:
        st = statuses[eid]
        if st == "INTACT":
            continue
        spec = EDGE_SPECS[eid]
        edge = model.edges[eid]
        prefix = f"[{st} | {eid} {spec.src}--({spec.mediator})-->{spec.dst} · {spec.label} | eff={eff[eid]:.2f}]"
        detail = f" Current: {edge.evidence}" if edge.evidence else ""
        repair_plan.append(f"{prefix} {spec.repair_hint}{detail}")
    if e_v < 0.30:
        repair_plan.append(
            "[Node e | Weak Open Ground] Create recurring premise-review windows (red-teaming or external audits) "
            "that permit reopening foundational assumptions."
        )
    if model.external_band_aids:
        repair_plan.append(
            f"[Remove External Patches] Fold temporary patches ({', '.join(model.external_band_aids)}) "
            "back into the native I/D/M loop to eliminate single-point firefighting."
        )
    if not repair_plan:
        repair_plan.append(
            "All six pathways meet the intact threshold with no major pathologies; keep stress-testing under real load."
        )

    return DiagnosticReport(
        model=model,
        static_profile=_static_profile(i_v, d_v, m_v),
        node_balance=node_balance,
        mean_closure=mean_closure,
        bottleneck_closure=bottleneck_closure,
        c_plus_min=c_plus_min,
        c_plus_mean=c_plus_mean,
        c_minus_min=c_minus_min,
        c_minus_mean=c_minus_mean,
        chiral_gaps=chiral_gaps,
        criteria_passed=criteria_passed,
        pathologies=pathologies,
        consistency_warnings=consistency_warnings,
        repair_plan=repair_plan,
    )


# =============================================================================
# 4. Text Report & Mermaid Diagram Rendering
# =============================================================================

def render_mermaid(report: DiagnosticReport) -> str:
    m = report.model
    lines = [
        "```mermaid",
        "flowchart LR",
        f'    I["I: Isolation ({m.nodes["I"]:.2f})"]',
        f'    D["D: Motive Force ({m.nodes["D"]:.2f})"]',
        f'    M["M: Manifestation ({m.nodes["M"]:.2f})"]',
        f'    e(("e: Open Ground ({m.nodes["e"]:.2f})"))',
        "    e -.-> I",
        "    e -.-> D",
        "    e -.-> M",
    ]
    link_styles: list[str] = [
        "    linkStyle 0 stroke:#888,stroke-width:1px,stroke-dasharray:2 3",
        "    linkStyle 1 stroke:#888,stroke-width:1px,stroke-dasharray:2 3",
        "    linkStyle 2 stroke:#888,stroke-width:1px,stroke-dasharray:2 3",
    ]
    idx = 3
    for eid in EDGE_ORDER:
        spec = EDGE_SPECS[eid]
        edge = m.edges[eid]
        st = edge.status()
        short_st = {"INTACT": "OK", "WEAK": "WEAK", "SEVERED": "BROKEN", "BYPASSED": "BYPASSED"}[st]
        lines.append(
            f'    {spec.src} -- "{eid} via {spec.mediator} | {spec.label} {edge.strength:.2f} [{short_st}]" --> {spec.dst}'
        )
        if st == "INTACT":
            link_styles.append(f"    linkStyle {idx} stroke:#2ca02c,stroke-width:2.5px")
        elif st == "WEAK":
            link_styles.append(f"    linkStyle {idx} stroke:#ff7f0e,stroke-width:2px,stroke-dasharray:6 3")
        else:
            link_styles.append(f"    linkStyle {idx} stroke:#d62728,stroke-width:2.5px,stroke-dasharray:4 4")
        idx += 1
    lines.extend(link_styles)
    lines.append("```")
    return "\n".join(lines)


def render_report(report: DiagnosticReport, include_mermaid: bool = False) -> str:
    m = report.model
    out = [
        "====================================================================",
        f"System : {m.name} (Domain: {m.domain})",
        f"Frame  : {m.frame or '[Unspecified]'}",
        f"Roles  : I={m.role_map.get('I', '-')} | D={m.role_map.get('D', '-')} | "
        f"M={m.role_map.get('M', '-')} | e={m.role_map.get('e', '-')}",
        "--------------------------------------------------------------------",
        f"Static Profile : {report.static_profile}",
        f"Node Scores    : I={m.nodes['I']:.2f}, D={m.nodes['D']:.2f}, M={m.nodes['M']:.2f}, e={m.nodes['e']:.2f} "
        f"(balance={report.node_balance:.2f})",
        f"Closure        : mean={report.mean_closure:.2f} | bottleneck={report.bottleneck_closure:.2f}",
        f"A_3 3-Cycles   : C+ (E1/E6/E4) mean={report.c_plus_mean:.2f}, min={report.c_plus_min:.2f} | "
        f"C- (E2/E3/E5) mean={report.c_minus_mean:.2f}, min={report.c_minus_min:.2f}",
        "S_3 Chiral Gaps: " + " | ".join(f"{k}={v:.2f}" for k, v in report.chiral_gaps.items()),
        "",
        "[Three Structural Criteria (§3.3.2.3)]",
    ]
    for cname, (ok, msg) in report.criteria_passed.items():
        flag = "PASS" if ok else "FAIL"
        out.append(f"  [{flag}] {cname}: {msg}")

    out.append("")
    out.append("[Six Mediated Pathways]")
    for eid in EDGE_ORDER:
        spec = EDGE_SPECS[eid]
        edge = m.edges[eid]
        st = edge.status()
        ev = f" -- {edge.evidence}" if edge.evidence else ""
        out.append(
            f"  {eid} {spec.src}--({spec.mediator})-->{spec.dst} [{spec.label}] "
            f"{edge.strength:.2f} ({st}){ev}"
        )

    if report.consistency_warnings:
        out.append("")
        out.append("[Consistency Warnings]")
        for w in report.consistency_warnings:
            out.append(f"  [!] {w}")

    out.append("")
    out.append("[Detected Pathologies]")
    if report.pathologies:
        for p in report.pathologies:
            out.append(f"  [{p.severity}] {p.title}: {p.detail}")
    else:
        out.append("  No significant pathologies detected.")

    out.append("")
    out.append("[Prioritized Repair Plan]")
    for step in report.repair_plan:
        out.append(f"  - {step}")

    if m.notes:
        out.append("")
        out.append(f"Notes: {m.notes}")

    if include_mermaid:
        out.append("")
        out.append(render_mermaid(report))

    return "\n".join(out)


# =============================================================================
# 5. Heuristic Free-Text Screener (explicitly Layer 3 draft for human review)
# =============================================================================

_NODE_CUES: dict[str, tuple[str, ...]] = {
    "I": (
        "rule", "policy", "process", "procedure", "boundary", "boundaries",
        "standard", "guardrail", "definition", "specification", "constraint",
        "architecture", "axiom", "safety", "citation", "kpi", "sop",
    ),
    "D": (
        "execute", "execution", "iterate", "iteration", "drive", "action",
        "inference", "deduction", "velocity", "generate", "generation",
        "release", "deploy", "deployment", "push",
    ),
    "M": (
        "feedback", "outcome", "result", "user", "customer", "reality",
        "phenomenon", "data", "evidence", "empirical", "validation",
        "welfare", "presentation", "counterexample", "telemetry",
    ),
    "e": (
        "openness", "open to", "reflect", "reflection", "falsif",
        "transparency", "transparent", "self-correct", "question premises", "revisable",
    ),
}

_EDGE_CUES: dict[str, tuple[str, ...]] = {
    "E1": ("enact", "follow through", "slide deck", "on paper", "paper-only", "deploy policy"),
    "E2": ("meaning", "internaliz", "blind compliance", "mechanical compliance", "buy-in", "motivation"),
    "E3": ("guardrail", "verif", "fact-check", "hallucinat", "unbounded", "citation check"),
    "E4": ("postmortem", "retrospective", "lessons learned", "regression test", "codif"),
    "E5": ("root cause", "distill", "abstract", "analyze feedback", "telemetry"),
    "E6": ("priority", "prioritiz", "triage", "firefight", "panic", "thrash", "alert fatigue"),
}

# Separate true absence cues from rigidity, runaway, and bypass cues
# so e.g. "rigid process" reinforces I instead of falsely penalizing I.
_NEG_CUES: tuple[str, ...] = (
    "lacks", "lacking", "lack of", "missing", "no ", "none", "without",
    "ignore", "ignoring", "severed", "severs", "cut off", "weak", "broken", "disconnect",
)
_RIGID_CUES: tuple[str, ...] = (
    "rigid", "bureaucratic", "bureaucracy", "dogmatic", "ossified",
    "paperwork", "on paper", "paper-only", "formalistic", "rubber-stamp",
)
_RUNAWAY_CUES: tuple[str, ...] = (
    "runaway", "unbounded", "out of control", "unchecked", "reckless",
)
_BYPASS_CUES: tuple[str, ...] = (
    "bypass", "skip", "skipping", "straight to", "directly to", "circumvent",
)
_OVER_CUES: tuple[str, ...] = (
    "obsessed", "only focused", "only cares", "only optimizes",
    "over-index", "excessive", "blindly",
)


def _has_any(text: str, cues: tuple[str, ...]) -> bool:
    return any(c in text for c in cues)


def screen_text_heuristic(text: str, name: str = "Screened Text Draft") -> SystemModel:
    """
    Heuristically builds a draft SystemModel from a plain-English description.
    Note: keyword cues are only a Layer 3 starting draft and never replace
    careful human verification of roles and evidence.
    """
    clauses = [c.strip() for c in re.split(r"[,.;!?\n]+", text) if c.strip()]
    nodes = {"I": 0.55, "D": 0.55, "M": 0.55, "e": 0.50}
    edge_scores = {eid: 0.55 for eid in EDGE_ORDER}
    edge_bypass = {eid: False for eid in EDGE_ORDER}
    edge_ev: dict[str, list[str]] = {eid: [] for eid in EDGE_ORDER}

    for raw_clause in clauses:
        cl = raw_clause.lower()
        is_neg = _has_any(cl, _NEG_CUES)
        is_rigid = _has_any(cl, _RIGID_CUES)
        is_runaway = _has_any(cl, _RUNAWAY_CUES)
        is_over = _has_any(cl, _OVER_CUES)
        is_bypass = _has_any(cl, _BYPASS_CUES)

        for k, cues in _NODE_CUES.items():
            if _has_any(cl, cues):
                if is_rigid and k == "I":
                    continue
                if is_runaway and k == "D":
                    continue
                if is_bypass and k == "I":
                    nodes["I"] = max(0.10, nodes["I"] - 0.20)
                elif is_neg:
                    nodes[k] = max(0.10, nodes[k] - 0.30)
                elif is_over:
                    nodes[k] = min(0.95, nodes[k] + 0.30)
                else:
                    nodes[k] = min(0.85, nodes[k] + 0.15)

        if is_rigid:
            nodes["I"] = min(0.95, nodes["I"] + 0.15)
            nodes["e"] = max(0.10, nodes["e"] - 0.20)
            edge_scores["E1"] = max(0.10, edge_scores["E1"] - 0.20)
            edge_scores["E4"] = max(0.10, edge_scores["E4"] - 0.20)

        if is_runaway:
            nodes["D"] = min(0.95, nodes["D"] + 0.20)
            nodes["I"] = max(0.10, nodes["I"] - 0.25)
            edge_scores["E3"] = max(0.10, edge_scores["E3"] - 0.30)

        for eid, cues in _EDGE_CUES.items():
            if _has_any(cl, cues):
                edge_ev[eid].append(raw_clause)
                if is_bypass and eid in ("E3", "E6"):
                    edge_bypass[eid] = True
                    edge_scores[eid] = min(edge_scores[eid], 0.20)
                elif is_neg:
                    edge_scores[eid] = max(0.10, edge_scores[eid] - 0.35)

    # Light downward coupling when a core pole is critically weak (< 0.30)
    if nodes["M"] < 0.30:
        for eid in ("E1", "E2", "E4", "E5"):
            edge_scores[eid] = min(edge_scores[eid], 0.25)
    if nodes["I"] < 0.30:
        for eid in ("E3", "E6"):
            edge_scores[eid] = min(edge_scores[eid], 0.25)
    if nodes["D"] < 0.30:
        for eid in ("E1", "E5"):
            edge_scores[eid] = min(edge_scores[eid], 0.25)

    return SystemModel(
        name=name,
        domain="Text Heuristic Draft",
        frame="Draft frame extracted from input text (verify fixed frame manually)",
        role_map={
            "I": "Rules/boundaries (draft)",
            "D": "Execution/drive (draft)",
            "M": "Feedback/outcomes (draft)",
            "e": "Openness/revision (draft)",
        },
        nodes=nodes,
        edges={
            eid: EdgeState(
                strength=edge_scores[eid],
                bypassed=edge_bypass[eid],
                evidence="; ".join(edge_ev[eid]) if edge_ev[eid] else "No explicit cue matched; default baseline",
            )
            for eid in EDGE_ORDER
        },
        notes="[Heuristic Draft -- Layer 3] Export with --dump-json and calibrate scores and evidence manually.",
    )


# =============================================================================
# 6. Four Built-In Domain Cases (Org / AI Product / Policy / Academic Paper)
# =============================================================================

def builtin_cases() -> list[SystemModel]:
    return [
        SystemModel(
            name="Hierarchical Corporation (Bureaucratic Rigorism)",
            domain="Organization",
            frame="Quarterly product delivery and process governance loop",
            role_map={
                "I": "SOPs, approval gates, KPI rules",
                "D": "Cross-team execution, reporting, process propulsion",
                "M": "Frontline customer reality and actual value delivered",
                "e": "Safe openness for staff to challenge outdated rules",
            },
            nodes={"I": 0.92, "D": 0.82, "M": 0.22, "e": 0.18},
            edges={
                "E1": EdgeState(0.25, evidence="Approval compliance is high while customer issues remain unresolved"),
                "E2": EdgeState(0.20, evidence="Staff execute for KPI checkboxes without seeing user value"),
                "E3": EdgeState(0.45, evidence="Deliverables pass checklists yet feel rigid and unhelpful"),
                "E4": EdgeState(0.15, evidence="No outcome-based postmortems; SOPs never shrink"),
                "E5": EdgeState(0.20, evidence="Support tickets pile up without root-cause rule updates"),
                "E6": EdgeState(0.35, evidence="Executive firefighting overrides filtered frontline signals"),
            },
        ),
        SystemModel(
            name="Unguarded AI Agent (Runaway / Drifting Product)",
            domain="AI Product",
            frame="Online inference, safety guardrails, and user-feedback loop",
            role_map={
                "I": "Refusal boundaries, fact-checking, citation rules, eval suite",
                "D": "Generation, tool calling, and rapid prompt iteration",
                "M": "Output reliability, user trust, and production incident signals",
                "e": "Honest suspension of uncertainty (e.g., Isolation Logic Ind)",
            },
            nodes={"I": 0.25, "D": 0.95, "M": 0.70, "e": 0.65},
            edges={
                "E1": EdgeState(0.45, evidence="Safety specs live in docs rather than the live inference chain"),
                "E2": EdgeState(0.40, evidence="Team optimizes benchmarks and speed; guardrails feel like drag"),
                "E3": EdgeState(0.20, bypassed=True, evidence="Drafts skip citation/fact checks and ship straight to users, causing hallucinations"),
                "E4": EdgeState(0.20, evidence="Production failures rarely become permanent regression evals"),
                "E5": EdgeState(0.30, evidence="Complaints are collected without root-cause boundary abstraction"),
                "E6": EdgeState(0.35, bypassed=True, evidence="Social-media backlash triggers ad-hoc prompt edits skipping triage"),
            },
            external_band_aids=["Manual PR / post-incident firefighting"],
        ),
        SystemModel(
            name="Research KPI Evaluation System (Metric Goodharting)",
            domain="Institutional Design",
            frame="Grant allocation, research output, and policy revision cycle",
            role_map={
                "I": "Publication counts, impact factors, and review rubrics",
                "D": "Grant writing, lab execution, and publishing",
                "M": "Genuine scientific breakthroughs, reproducibility, long-term utility",
                "e": "Tolerance for paradigm challenges and slow high-risk work",
            },
            nodes={"I": 0.88, "D": 0.78, "M": 0.60, "e": 0.28},
            edges={
                "E1": EdgeState(0.72, evidence="Metrics powerfully drive paper and grant volume"),
                "E2": EdgeState(0.35, evidence="Incentives drift toward metric-chasing over deep questions"),
                "E3": EdgeState(0.68, evidence="Peer review enforces format standards cleanly"),
                "E4": EdgeState(0.20, evidence="Decade-scale outcomes rarely revise evaluation rules"),
                "E5": EdgeState(0.22, evidence="Replication crises or cross-field breakthroughs fail to update rubrics"),
                "E6": EdgeState(0.50, evidence="Funding responds to hot topics, though with short horizons"),
            },
        ),
        SystemModel(
            name="Purely Speculative Interdisciplinary Paper (Unanchored Formal Closure)",
            domain="Academic Argument",
            frame="Single-paper loop linking axioms, deduction, and empirical falsification",
            role_map={
                "I": "Core axioms, definitions, and falsifiability criteria",
                "D": "Deductive derivation, counterexample search, and revision",
                "M": "Empirical facts, counterexamples, and peer comprehension",
                "e": "Author willingness to retract failed claims and mark open gaps",
            },
            nodes={"I": 0.85, "D": 0.80, "M": 0.35, "e": 0.55},
            edges={
                "E1": EdgeState(0.55, evidence="Axioms yield rich qualitative explanatory narratives"),
                "E2": EdgeState(0.60, evidence="Ambitious blueprint continually motivates further derivation"),
                "E3": EdgeState(0.70, evidence="Local formal logic steps are clean and consistent"),
                "E4": EdgeState(0.18, evidence="Few rigid quantitative tests feed back to revise bridge postulates"),
                "E5": EdgeState(0.20, evidence="External counterexamples rarely tighten term/role assignments"),
                "E6": EdgeState(0.45, evidence="Critiques receive replies, often by adding extra layers"),
            },
        ),
    ]


# =============================================================================
# 7. Self-Tests & CLI Entry Point
# =============================================================================

def run_self_tests() -> None:
    cases = {c.name: diagnose(c) for c in builtin_cases()}

    bureaucrat = cases["Hierarchical Corporation (Bureaucratic Rigorism)"]
    bureaucrat_codes = {p.code for p in bureaucrat.pathologies}
    assert "BUREAUCRATIC_RIGORISM" in bureaucrat_codes
    assert "CLOSED_GROUND" in bureaucrat_codes
    assert not bureaucrat.criteria_passed["Criterion 3: Six-Fold Role-Invariant Closure"][0]

    ai_rep = cases["Unguarded AI Agent (Runaway / Drifting Product)"]
    ai_codes = {p.code for p in ai_rep.pathologies}
    assert "UNANCHORED_DRIFT" in ai_codes
    assert "MEDIATOR_BYPASS" in ai_codes
    assert "EXTERNAL_BAND_AID" in ai_codes
    assert not ai_rep.criteria_passed["Criterion 2: Non-Bypassable Mediator"][0]

    kpi = cases["Research KPI Evaluation System (Metric Goodharting)"]
    assert kpi.chiral_gaps["(I M)"] >= 0.40

    # Consistency warning on inflated edge over a weak pole
    fake_strong = builtin_cases()[0]
    fake_strong.edges["E1"] = EdgeState(0.90, evidence="Inflated claim")
    rep_fake = diagnose(fake_strong)
    assert any("E1" in w for w in rep_fake.consistency_warnings)

    # JSON round-trip check
    roundtrip = SystemModel.from_dict(builtin_cases()[0].to_dict())
    assert roundtrip.to_dict() == builtin_cases()[0].to_dict()

    # Heuristic screener check ("rigid process" must not weaken I)
    h_model = screen_text_heuristic(
        "Only focused on rules and execution drive, with no user feedback or retrospective, rigid process."
    )
    h_codes = {p.code for p in diagnose(h_model).pathologies}
    assert "BUREAUCRATIC_RIGORISM" in h_codes

    # Healthy closed-loop baseline triggers zero pathologies
    healthy = SystemModel(
        name="Healthy Loop Baseline",
        domain="Test",
        frame="Fixed test frame",
        role_map={"I": "I", "D": "D", "M": "M", "e": "e"},
        nodes={"I": 0.8, "D": 0.8, "M": 0.8, "e": 0.7},
        edges={eid: EdgeState(0.8) for eid in EDGE_ORDER},
    )
    h_rep = diagnose(healthy)
    assert not h_rep.pathologies
    assert all(ok for ok, _ in h_rep.criteria_passed.values())


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="NFAT External System I-D-M Structural Diagnostic Tool")
    parser.add_argument("--input", type=str, help="Path to a custom SystemModel JSON file")
    parser.add_argument("--text", type=str, help="Free-text heuristic screen (Layer 3 draft)")
    parser.add_argument("--mermaid", action="store_true", help="Append a Mermaid flowchart")
    parser.add_argument("--dump-json", action="store_true", help="Print draft model JSON for manual editing")
    args = parser.parse_args(argv)

    if args.input:
        with open(args.input, "r", encoding="utf-8") as f:
            data = json.load(f)
        model = SystemModel.from_dict(data)
        print(render_report(diagnose(model), include_mermaid=args.mermaid))
        return

    if args.text:
        model = screen_text_heuristic(args.text)
        if args.dump_json:
            print(json.dumps(model.to_dict(), ensure_ascii=False, indent=2))
            print()
        print(render_report(diagnose(model), include_mermaid=args.mermaid))
        return

    run_self_tests()
    print("[OK] All diagnostic self-tests passed! Running four built-in domain cases:\n")
    for idx, case in enumerate(builtin_cases()):
        print(render_report(diagnose(case), include_mermaid=(args.mermaid and idx == 0)))
        print()


if __name__ == "__main__":
    main(sys.argv[1:])