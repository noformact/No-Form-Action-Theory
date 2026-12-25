# NFAT Structural Diagnostic Tool (`nfat_diagnose.py`)

A zero-dependency Python toolkit for auditing real-world systems — organizations, AI products, institutional policies, and academic arguments — using the **Isolation (`I`) – Motive Force (`D`) – Manifestation (`M`)** triadic closure model from *No Form Action Theory (NFAT)* by Hongbo Sun (Version 12, December 19, 2026).

---

## Theoretical Foundation

Every well-defined system operating inside a fixed analytical frame maps onto three mutually irreducible actions anchored in an open, revisable neutral ground (`e`):

- **`I` (Isolation)**: Boundaries, rules, definitions, guardrails, SOPs, eval suites, axioms.
- **`D` (Motive Force)**: Execution, iteration, inference, generation, operational propulsion.
- **`M` (Manifestation)**: Direct outcomes, user experience, empirical evidence, real-world feedback.
- **`e` (Open Ground)**: Zero-determinacy openness permitting foundational premises to be questioned and revised.

These poles interact across the six directed mediated edges of the complete directed graph $\vec{K}_3$ under the symmetric group $S_3 \cong \mathrm{Aut}(V_4)$:

| Edge | Pathway | Label | Role in System Health |
| :--- | :--- | :--- | :--- |
| **`E1`** | `I --(D)--> M` | Enactment | Rules become real outcomes via active execution. |
| **`E2`** | `I --(M)--> D` | Meaning-Driven Agency | Rules inspire genuine motivation via visible value. |
| **`E3`** | `D --(I)--> M` | Bounded Output | Execution produces trustworthy results via guardrails. |
| **`E4`** | `D --(M)--> I` | Codified Learning | Practice updates rules via observable outcomes. |
| **`E5`** | `M --(D)--> I` | Feedback Abstraction | Raw signals distill into durable structure via analysis. |
| **`E6`** | `M --(I)--> D` | Bounded Response | Incoming signals guide action via priority filters. |

### Group-Theoretic Health Indicators

- **Two oriented $A_3$ 3-cycles**:
  - **$\mathcal{C}_+$ (`E1`, `E6`, `E4`)**: delivery, bounded response, and codified learning.
  - **$\mathcal{C}_-$ (`E2`, `E3`, `E5`)**: meaning alignment, bounded output, and feedback abstraction.
- **Three $S_3$ chiral duality pairs** (large gaps $\ge 0.40$ flag one-sided dominance):
  - **`(I M)`**: `E1` (top-down enactment) vs. `E5` (bottom-up abstraction)
  - **`(I D)`**: `E2` (meaning-driven agency) vs. `E4` (codified learning)
  - **`(D M)`**: `E3` (bounded output) vs. `E6` (bounded response)
- **Three Structural Criteria (§3.3.2.3)**:
  1. **Fixed Frame & Role Assignment** — explicit single frame with no mid-analysis role drift.
  2. **Non-Bypassable Mediator** — direct jumps skipping the required mediator (`bypassed: true`) fail and count as `0.0` effective mediated strength.
  3. **Six-Fold Role-Invariant Closure** — all six pathways must meet the intact threshold ($\ge 0.55$) without recruiting unmodeled fourth-party patches (`external_band_aids`).

---

## Features

- Evaluates vertex balance (normalized Shannon entropy across `I/D/M`), mean closure, bottleneck closure, $A_3$ cycle health, and $S_3$ chiral asymmetry
- Classifies static dominance profiles using the 8-type scheme (§3.3.3.2)
- Automatically detects structural pathologies:
  - `DEAD_SYSTEM` (Ch. 6.5 $v_{\mathrm{sys}} \approx 0$ degeneracy)
  - `BUREAUCRATIC_RIGORISM` (strong `I+D` severed from `M` feedback)
  - `UNANCHORED_DRIFT` (strong `D` lacking `I` guardrails / `E3`)
  - `REACTIVE_THRASHING` (strong `M+D` lacking `I` filtering / `E6`)
  - `DOGMATIC_FORMALISM` (isolated `I`)
  - `ANALYSIS_PARALYSIS` (missing `D`)
  - `REIFYING_COLLAPSE` (`D` suppressed to force `I ≡ M`)
  - `PASSIVE_OVERLOAD` (isolated `M`)
  - `MEDIATOR_BYPASS` (illegal shortcut skipping mediator)
  - `EXTERNAL_BAND_AID` (reliance on 4th-party patches)
  - `CLOSED_GROUND` (`e < 0.30`, premises immune to revision)
  - `CHIRAL_ASYM_*` (severe asymmetry inside an $S_3$ pair)
- Flags **node–edge consistency warnings** when an edge claims strength $\ge 0.60$ over a pole scored $< 0.30$
- Generates a **prioritized repair plan** sorted by weakest effective edge
- Exports color-coded **Mermaid flowcharts** (green solid = intact, orange dashed = weak, red dashed = broken/bypassed)
- Includes four built-in domain cases (Organization, AI Product, Institutional Design, Academic Argument) and self-tests

---

## Quick Start

**Requirements**: Python 3.9+ (standard library only; zero external dependencies).

### 1. Run Self-Tests & Built-In Domain Demos

```bash
python nfat_diagnose.py --mermaid
```

### 2. Screen Plain English Text (Layer 3 Heuristic Draft)

```bash
python nfat_diagnose.py \
  --text "Team only focused on release velocity and generation, skipping guardrails straight to user output, with no postmortem." \
  --dump-json --mermaid
```

> **Epistemic Notice**: `--text` uses transparent keyword heuristics strictly as a draft generator. It cannot replace rigorous human judgment on fixed framing, role assignment, and empirical evidence. Always review and refine the JSON output before relying on a diagnosis.

### 3. Audit a Custom JSON Model

```bash
python nfat_diagnose.py --input my_system.json --mermaid
```

---

## Custom JSON Schema (`my_system.json`)

```json
{
  "name": "Example Engineering Team",
  "domain": "Organization",
  "frame": "Sprint delivery and incident-learning cycle",
  "role_map": {
    "I": "Architecture specs, code review gates, SLOs",
    "D": "Feature coding, deployment, debugging",
    "M": "Production reliability and customer outcomes",
    "e": "Psychological safety to question legacy assumptions"
  },
  "nodes": {
    "I": 0.70,
    "D": 0.85,
    "M": 0.65,
    "e": 0.60
  },
  "edges": {
    "E1": { "strength": 0.72, "bypassed": false, "evidence": "Specs routinely reach production" },
    "E2": { "strength": 0.60, "bypassed": false, "evidence": "Team understands SLO trade-offs" },
    "E3": { "strength": 0.30, "bypassed": true,  "evidence": "Hotfixes skip review gates under deadline pressure" },
    "E4": { "strength": 0.40, "bypassed": false, "evidence": "Postmortems happen occasionally but follow-up slips" },
    "E5": { "strength": 0.55, "bypassed": false, "evidence": "Metrics reviewed weekly; root causes sometimes missed" },
    "E6": { "strength": 0.62, "bypassed": false, "evidence": "On-call triage separates Sev-1 from backlog" }
  },
  "external_band_aids": ["Heroic weekend debugging by lead architect"],
  "frame_shifts_noted": false,
  "notes": "Focus next quarter on closing E3 and E4."
}
```

---

## Python API Usage

```python
from nfat_diagnose import EdgeState, SystemModel, diagnose, render_report

model = SystemModel(
    name="Sample Policy Loop",
    domain="Institutional Design",
    frame="Annual rule enforcement and revision",
    role_map={
        "I": "Written regulations",
        "D": "Enforcement and auditing",
        "M": "Public welfare outcomes",
        "e": "Sunset clauses and open review",
    },
    nodes={"I": 0.90, "D": 0.80, "M": 0.25, "e": 0.20},
    edges={
        "E1": EdgeState(0.30, evidence="Rules enforced procedurally with poor real impact"),
        "E2": EdgeState(0.20, evidence="Compliance divorced from public purpose"),
        "E3": EdgeState(0.50, evidence="Procedures remain consistent on paper"),
        "E4": EdgeState(0.15, evidence="No outcome-driven rule revision"),
        "E5": EdgeState(0.20, evidence="Citizen complaints rarely distilled into amendments"),
        "E6": EdgeState(0.40, evidence="Ad-hoc responses during media spikes"),
    },
)

report = diagnose(model)
print(render_report(report, include_mermaid=True))
```

---

## Roadmap

- Interactive single-file HTML visualizer (sliders for `I`, `D`, `M`, `e`, and `E1`–`E6` with live pathology & graph updates)
- `pytest` unit test suite and package metadata (`pyproject.toml`)
- Time-series tracking to monitor closure scores and chiral gaps across quarters/releases

---

## Reference

- Hongbo Sun, *No Form Action Theory* (Version 12, December 19, 2026):
  - §3.3.2.3 (Three structural criteria for No Form Integrated Transformation)
  - §3.3.3.2 (Static 8-type dominance taxonomy)
  - Ch. 6.5 (Dead-system triviality exclusion)
  - §7.2.4.3 ($\vec{K}_3$ six mediated pathways, $A_3$ cycles, and $S_3$ chiral duality)

## License

- Apache-2.0