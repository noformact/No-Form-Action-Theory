# Isolation Logic (`isolation_logic.py`)

A zero-dependency Python prototype of **Isolation Logic** — the two-stratum, four-valued logical system unifying classical formal logic and dialectical logic from **Chapter 3.12** of *No Form Action Theory (NFAT)* by Hongbo Sun (Version 12, December 19, 2026).

---

## Overview

Rather than collapsing dialectical indeterminacy into a single flat multi-valued lattice (such as Kleene's $K_3$ or Belnap's $\mathbf{L}_4$), Isolation Logic partitions its total valuation universe $V$ into two coupled operational strata that share the classical Boolean core $B_2 = \{F, T\}$:

$$
V = V_{\mathrm{dial}} \cup L = \{F,\, T,\, T \mid F,\, \mathrm{Ind}\}, \qquad B_2 = V_{\mathrm{dial}} \cap L = \{F, T\}
$$

- **Dialectical stratum** $V_{\mathrm{dial}} = \{F, T, \mathrm{Ind}\}$: $\mathrm{Ind}$ represents an active synthesis of mutually opposing poles ($\mathrm{unify}(T, F) = \mathrm{Ind}$). Under `unify`, $V_{\mathrm{dial}}$ forms a commutative, idempotent join-semilattice with top element $\mathrm{Ind}$.
- **Formal lattice stratum** $L = \{F, T \mid F, T\}$: linearly ordered by $F \le T \mid F \le T$, where $T \mid F$ (not distinguished from $F \mid T$) denotes the formal disjunctive commitment *true-or-false*. $(L, \wedge, \vee, \neg_F, F, T)$ is the unique three-element **centered Kleene algebra** (bounded distributive De Morgan lattice satisfying Kalman's normality law $x \wedge \neg_F x \le T \mid F \le y \vee \neg_F y$ and $\neg_F(T \mid F) = T \mid F$).
- **Cross-layer coupling**:
  - Projection $\pi: V \to L$ maps $\mathrm{Ind} \mapsto T \mid F$ and fixes $L$ pointwise.
  - Ascent $\sigma: V \to V_{\mathrm{dial}}$ maps $T \mid F \mapsto \mathrm{Ind}$ and fixes $V_{\mathrm{dial}}$ pointwise.
  - Restricted to $V_{\mathrm{dial}}$ and $L$, $\pi$ and $\sigma$ are mutually inverse bijections exchanging $\mathrm{Ind} \leftrightarrow T \mid F$ while fixing $B_2$.
  - Inverse decomposition $\mathrm{oppose}: \{\mathrm{Ind}\} \to \{\{T, F\}\}$ returns the unordered opposing dyad `frozenset({Val.F, Val.T})` (not a fifth truth value in $V$).
- **Full-universe algebra ($V$)**: pulling $(\wedge, \vee, \neg_F, \to_K)$ back along the idempotent retraction $\pi$ makes $V$ a **1-inflation (retract extension)** of $L$ — associativity, commutativity, distributivity, and De Morgan's laws hold strictly, while idempotency, absorption, and double negation hold up to $\pi$ (since $\mathrm{Ind} \wedge \mathrm{Ind} = \neg_F\neg_F\mathrm{Ind} = T \mid F$).

Resolving $\mathrm{Ind}$ back to classical bivalence proceeds strictly in **two stages**:
1. **Stage 1 (Algebraic Projection)**: $\pi(\mathrm{Ind}) = T \mid F$ commits formally to the binary space without picking a pole.
2. **Stage 2 (Contextual Terminal Selection)**: an external normative rule, evidentiary standard, or policy maps $T \mid F \mapsto T$ or $F$ in $B_2$.

---

## Features

- Strictly typed two-stratum universe (`Val.F`, `Val.T`, `Val.TF`, `Val.IND`) with domain enforcement on `oppose`
- Full truth-functional operators (`not_f`, `meet`, `join`, `imp_k`, `unify`) and cross-layer maps (`pi`, `sigma`)
- Exact **Minkowski elementwise set-lifting** (`iota`, `from_iota`, `minkowski_*`) verified against $L$
- Frozen dataclass formula AST (`Var`, `Const`, `NotF`, `And`, `Or`, `ImpK`, `Unify`, `Pi`, `Sigma`) with Python operators `~`, `&`, `|`, and `.implies()`
- Comparison of truth-functional set-lifting vs. correlated Stage 2 **`supervaluate()`**
- Three consequence relations: strict **$K_3$** (`entails_k3`), tolerant paraconsistent **$LP$** (`entails_lp`), and Dunn–Kalman **order-entailment** (`entails_order`)
- **Weakest-link provenance diagnostic** (`weakest_links`) and explicit two-stage resolver (`stage1_project`, `stage2_resolve`)
- Exhaustive algebraic & metatheoretic self-test suite (`verify_algebra()`), including $\preceq_{\mathrm{info}}$-monotonicity proving that Strengthened Liar operators (`NotDetTrue` / `DetTrue`) are undefinable in the object-language algebra of $L$
- Built-in demos for all §3.12.2 applications: Trolley Problem, Judge's Verdict (Insider Trading), Liar Paradox, Barber Paradox, and Russell's Paradox

---

## Quick Start

**Requirements**: Python 3.9+ (3.10+ recommended), standard library only — no third-party packages required.

```bash
python isolation_logic.py
```

### Expected Output

```text
[OK] All algebraic axioms, Minkowski lifting, consequence relations, and ⪯_info-monotonicity checks from §3.12 passed!

=== 1. The Trolley Problem (Two-Stage Normative Resolution) ===
Utilitarian (T) + Deontological (F) -> unify = Ind -> Stage 1 π = T | F
Stage 2 (aggregate life-preservation priority): T (pull the lever)
Stage 2 (deontological non-maleficence priority): F (do not pull the lever)

=== 2. The Judge's Verdict / Insider Trading Case (with Weakest-Link Provenance) ===
Prosecution conjunction ((P1 ∧ P2) ∧ P3) = T | F; ¬_F = T | F; σ ascent = Ind
Weakest evidentiary links: [('P3', 'Ind', 'T | F')]
Defense proposition P4 = Ind
Criminal ('beyond a reasonable doubt'): F (Not Guilty)
Civil ('preponderance of the evidence', weight=0.60): T (Civilly Liable)

=== 3. Paradox Diagnostics (Liar / Barber / Russell) ===
Liar cycle: Ind --π--> T | F --not_F--> T | F --σ--> Ind (closed fixed point=True)
Barber Paradox: barber exists = F, ¬∃b = T (classical reductio, not Ind)
Russell's Paradox: legitimate set A∈A = F (Regularity); naive comprehension R∈R = Ind (boundary-violation diagnostic)
Non-explosion check: P, ¬_F P ⊨_LP Q ? False
```

---

## Usage Examples

### Conflict Synthesis, Weakest-Link Provenance & Two-Stage Resolution

```python
from isolation_logic import Val, Var, pi, sigma, oppose, unify, weakest_links, stage2_resolve

p1, p2, p3 = Var("P1"), Var("P2"), Var("P3")
env = {"P1": Val.T, "P2": Val.T, "P3": Val.IND}

case = p1 & p2 & p3
val = case.eval(env)                   # Val.TF ("T | F")
links = weakest_links(case, env)       # [('P3', Val.IND, Val.TF)]

# Two-stage resolution: explicit external policy selects a pole in {F, T}
s1, criminal = stage2_resolve(val, lambda _: Val.F, "C_pros")  # (Val.TF, Val.F)
s1, civil = stage2_resolve(val, lambda _: Val.T, "C_pros")     # (Val.TF, Val.T)

# Dialectical unification & inverse decomposition
ind = unify(Val.T, Val.F)              # Val.IND ("Ind")
dyad = oppose(ind)                     # frozenset({Val.F, Val.T})
assert pi(ind) is Val.TF and sigma(Val.TF) is Val.IND
```

### Set-Lifting vs. Supervaluation & Non-Explosive Consequence

```python
from isolation_logic import Val, Var, supervaluate, entails_lp, entails_k3, entails_order

p, q = Var("P"), Var("Q")

# Truth-functional Minkowski lifting vs. correlated Stage 2 supervaluation
assert (p | ~p).eval({"P": Val.IND}) is Val.TF
assert supervaluate(p | ~p, {"P": Val.IND}) is Val.T

# Non-explosion in LP and order-entailment vs. vacuous explosion in K_3
assert entails_lp([p, ~p], q) is False
assert entails_order(p & ~p, q) is False
assert entails_k3([p, ~p], q) is True
```

---

## Truth Tables

### Formal Lattice Stratum $L = \{F, T \mid F, T\}$ (pulled back from $V$ via $\pi$)

| $\wedge$ | $F$ | $T \mid F$ | $T$ |
| :--- | :---: | :---: | :---: |
| **$F$** | $F$ | $F$ | $F$ |
| **$T \mid F$** | $F$ | $T \mid F$ | $T \mid F$ |
| **$T$** | $F$ | $T \mid F$ | $T$ |

| $\vee$ | $F$ | $T \mid F$ | $T$ |
| :--- | :---: | :---: | :---: |
| **$F$** | $F$ | $T \mid F$ | $T$ |
| **$T \mid F$** | $T \mid F$ | $T \mid F$ | $T$ |
| **$T$** | $T$ | $T$ | $T$ |

| $\to_K$ | $F$ | $T \mid F$ | $T$ |
| :--- | :---: | :---: | :---: |
| **$F$** | $T$ | $T$ | $T$ |
| **$T \mid F$** | $T \mid F$ | $T \mid F$ | $T$ |
| **$T$** | $F$ | $T \mid F$ | $T$ |

Formal negation: $\neg_F(F) = T$, $\neg_F(T) = F$, $\neg_F(T \mid F) = T \mid F$, and $\neg_F(\mathrm{Ind}) = \mathrm{not}_F(\pi(\mathrm{Ind})) = T \mid F$.

### Dialectical Stratum $V_{\mathrm{dial}} = \{F, T, \mathrm{Ind}\}$ (extended to $V$ via $\sigma$)

| `unify` | $F$ | $T$ | $\mathrm{Ind}$ |
| :--- | :---: | :---: | :---: |
| **$F$** | $F$ | $\mathrm{Ind}$ | $\mathrm{Ind}$ |
| **$T$** | $\mathrm{Ind}$ | $T$ | $\mathrm{Ind}$ |
| **$\mathrm{Ind}$** | $\mathrm{Ind}$ | $\mathrm{Ind}$ | $\mathrm{Ind}$ |

---

## API Reference

| Category | Symbols |
| :--- | :--- |
| **Values & Sets** | `Val` (`F`, `T`, `TF`, `IND`), `ALL_V`, `V_DIAL`, `LATTICE`, `B2`, `OPPOSITION_DYAD`, `DES_STRICT`, `DES_TOLERANT` |
| **Cross-Layer Maps & Orders** | `pi(x)`, `sigma(x)`, `oppose(x)`, `l_leq(a, b)`, `info_leq(a, b)` |
| **Core Operators** | `not_f(x)`, `meet(a, b)`, `join(a, b)`, `imp_k(a, b)`, `unify(a, b)` |
| **Set-Lifting** | `iota(x)`, `from_iota(subset)`, `minkowski_not(x)`, `minkowski_meet(a, b)`, `minkowski_join(a, b)` |
| **Formula AST** | `Expr`, `Var`, `Const`, `NotF`, `And`, `Or`, `ImpK`, `Unify`, `Pi`, `Sigma` |
| **Supervaluation & Provenance** | `supervaluate(expr, env)`, `flatten_conjunction(expr)`, `weakest_links(expr, env)` |
| **Two-Stage Resolution** | `stage1_project(val)`, `stage2_resolve(val, policy, label="P")` |
| **Consequence Relations** | `entails_k3`, `entails_lp`, `entails_order`, `is_k3_tautology`, `is_lp_tautology` |
| **Verification & Demos** | `is_info_monotone_unary(fn)`, `verify_algebra()`, `demo_applications()` |

---

## Practical Use Cases

Beyond formal logic research, the dual-stratum pattern in `isolation_logic.py` provides a lightweight uncertainty and conflict-handling middleware for AI/LLM and RAG pipelines:

- Instead of forcing contradictory or incomplete sources into a premature Boolean answer (hallucinated certainty), synthesize conflicts with `unify(T, F) = Ind` and project to `T | F`.
- Use `weakest_links()` to pinpoint exactly which sub-claims keep a conjunctive conclusion unresolved.
- Require an explicit domain policy (`stage2_resolve`) to commit to a terminal action in `{F, T}`.

---

## Roadmap

- Multidimensional Isolation Logic extension for arbitrary partitions $|\Lambda| \ge 3$ (Chapter 3.13.2)
- `pytest` unit test suite and package metadata (`pyproject.toml`)
- Lean 4 formalization of the Chapter 3.12 algebraic axioms and $\preceq_{\mathrm{info}}$-monotonicity theorem

---

## Reference

- Hongbo Sun, *No Form Action Theory* (Version 12, December 19, 2026), **Chapter 3.12**: *"Isolation logic: the unification of formal logic and dialectical logic"*, pp. 255–265.

## License

`[Choose a license before publishing, e.g., MIT or Apache-2.0]`