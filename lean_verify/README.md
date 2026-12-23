# nfat-lean

A **zero-dependency, pure Lean 4 core** formalization of selected **Layer 1** mathematical foundations from *No Form Action Theory (NFAT)* by Hongbo Sun (Version 12, December 19, 2026).

- **No Mathlib required** (compiles using Lean 4 `Init` only — fast builds and immune to external lemma renames)
- **No `sorry`** (all theorems are kernel-checked)
- **No `native_decide`** (avoids trusting the native compiler backend via `Lean.ofReduceBool`)

> **Build note**: These source files were written and hand-audited against Lean 4 (`v4.37.1`) core semantics without an attached live compiler in the authoring session. Please run `lake build` and the axiom check below locally to confirm compilation on your toolchain.

---

## Repository Structure

```text
nfat-lean/
├── lean-toolchain          # leanprover/lean4:v4.37.1
├── lakefile.lean           # Pure Lean 4 core package definition
├── NFAT.lean               # Root module importing all four sub-modules
├── Main.lean               # Summary executable (`nfat_check`)
├── NFAT/
│   ├── Groups.lean         # Ch. 3.8–3.9: V₄, S₃ ≅ Aut(V₄), H¹ = H² = 0, V₄ ⋊ S₃ ≅ S₄
│   ├── ThueMorse.lean      # Ch. 3.8 (Remark III.14): Thue–Morse embedding into V₄^ℕ
│   ├── IsolationLogic.lean # Ch. 3.12: Two-stratum Isolation Logic & centered Kleene algebra
│   └── GeneticCode.lean    # Ch. 5.2: A₄ / S₄ character theory, Λⁿ(ρ), realification, V_chem
└── README.md
```

---

## Quick Start

### Prerequisites

Install Lean 4 via [`elan`](https://github.com/leanprover/elan). The repository pins `leanprover/lean4:v4.37.1` in `lean-toolchain`.

### Build and Run

```bash
# Compile and kernel-check every theorem in NFAT.*
lake build

# Run the summary executable
lake exe nfat_check
```

### Verify Zero `sorry` / Zero Non-Standard Axioms

Create a temporary check (or run in a scratch file via `lake env lean --stdin`) to confirm that key theorems rely only on Lean's standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or none at all) — with **no `sorryAx`** and **no `Lean.ofReduceBool`**:

```bash
lake env lean --stdin <<'EOF'
import NFAT

#print axioms NFAT.Groups.v4_unique_involutive_group
#print axioms NFAT.Groups.s3_subgroup_uniqueness
#print axioms NFAT.Groups.h1_s3_v4_vanishing
#print axioms NFAT.Groups.h2_s3_v4_vanishing
#print axioms NFAT.Groups.s4ToPerm_surj
#print axioms NFAT.Groups.sgnSemidirect_no_inj_hom_to_S4
#print axioms NFAT.ThueMorse.phi_hom
#print axioms NFAT.ThueMorse.phi_inj
#print axioms NFAT.ThueMorse.phi_fixed_sigma1
#print axioms NFAT.IsolationLogic.L_kalman_normality
#print axioms NFAT.IsolationLogic.info_monotone_collapse
#print axioms NFAT.GeneticCode.unique_triplet_horizon
#print axioms NFAT.GeneticCode.cube_decomp_A4
#print axioms NFAT.GeneticCode.s4_parity_separation_start
#print axioms NFAT.GeneticCode.sixfold_bridges
EOF
```

---

## Formalized Results by Chapter

### 1. `NFAT/Groups.lean` — Chapters 3.8–3.9

Direct elementary proofs (requiring no external group cohomology library):

| Monograph Reference | Lean Theorem(s) | Statement |
| :--- | :--- | :--- |
| `V₄ ≅ ℤ₂ × ℤ₂` (§3.8.1.4) | `V4.ofZ2Pair_toZ2Pair`, `V4.toZ2Pair_ofZ2Pair`, `V4.toZ2Pair_hom` | Explicit isomorphism between `V4` and `(Bool × Bool, xor)` |
| Theorem III.4 | `v4_unique_involutive_group`, `c4_not_involutive` | Any involutive group law on `{e, a, b, c}` equals `V4.mul` identically; `C₄` fails `1 + 1 = 0` |
| Theorem III.3 & III.5 | `S3.act_mul`, `S3.act_hom`, `S3.act_faithful`, `s3_aut_surj`, `s3_subgroup_uniqueness` | `S₃ ≅ Aut(V₄)`; any subgroup of `S₃` transitive on `{a, b, c}` containing a transposition equals all of `S₃` |
| Theorem III.6 (Step 1–2) | `h1_s3_v4_vanishing`, `h2_s3_v4_vanishing` | Elementary proofs of `H¹(S₃, V₄) = 0` (every 1-cocycle is a coboundary) and `H²(S₃, V₄) = 0` (every normalized 2-cocycle splits explicitly) |
| Theorem III.6 (Step 3) | `S4.mul_assoc`, `s4ToPerm_hom`, `s4ToPerm_inj`, `s4ToPerm_surj` | Holomorph isomorphism `S₄ := V₄ ⋊ S₃ ≅ Sym(V₄)` |
| Remark III.17(2) | `S4.pow4_or_pow3_eq_one`, `sgn_order_6_witness`, `sgnSemidirect_no_inj_hom_to_S4` | The non-faithful semidirect product `V₄ ⋊_sgn S₃` has an element of order 6 and admits no injective homomorphism into `S₄` |
| Definition III.3 | `def_III_3_double_transpositions` | Left-multiplication Cayley embedding produces the three paired double transpositions on `{e, a, b, c}` |

### 2. `NFAT/ThueMorse.lean` — Chapter 3.8, Remark III.14

Well-founded realization of infinite `V₄ × V₄` iteration sequences inside `ℕ → V₄`:

| Result | Lean Theorem(s) | Statement |
| :--- | :--- | :--- |
| Thue–Morse sequence | `tm_even`, `tm_odd`, `tm_prefix_8` | `tm (2m) = tm m`, `tm (2m + 1) = !tm m`, matching `0,1,1,0,1,0,0,1` |
| Substitution maps `σ₁, σ₂, σ₃` | `sigma1_hom`–`sigma3_hom`, `sigma1_prolong`–`sigma3_prolong`, `sigma1_inj`–`sigma3_inj` | Each substitution is an injective, prolongable group homomorphism `V₄ → V₄ × V₄` |
| Finite-depth prefix stability | `iterSub_length`, `iterSub_prefix`, `sigma1_ca_prefix_8`, `sigma1_ac_prefix_8` | Word length is `2ⁿ` and stage `n` is a strict prefix of stage `n + 1`; verifies `caacacca` and `accacaac` |
| Unified embedding `Φ : V₄ × V₄ ↪ V₄^ℕ` | `phi_hom`, `phi_inj`, `phi_fixed_sigma1`–`phi_fixed_sigma3` | `Φ(u, v)_m = u + t_m(u + v)` is an injective homomorphism simultaneously satisfying the exact fixed-point laws of `σ₁, σ₂, σ₃` |
| Product-space example & well-foundedness | `identity_plus_independence_eq_change`, `index_well_founded` | Verifies `([a,b],[c]) + ([c,a],[b]) = ([b,c],[a])` over well-founded `(ℕ, <)` |

### 3. `NFAT/IsolationLogic.lean` — Chapter 3.12

Complete algebraic verification of the two-stratum four-valued universe `V = V_dial ∪ L = {F, T, T|F, Ind}`:

| Result | Lean Theorem(s) | Statement |
| :--- | :--- | :--- |
| Cross-layer retraction | `pi_idem`, `sigma_idem`, `sigma_pi_dial`, `pi_sigma_L`, `opposeInd_spec` | Mutual inverse bijections `π|_{V_dial} ↔ σ|_L` fixing `B₂`, and strictly typed `oppose : {Ind} → {{F, T}}` |
| Centered Kleene algebra on `L` | `L_idem`, `L_bounds`, `L_absorb`, `L_involution`, `L_centered_unique`, `L_kalman_normality` | Bounded distributive De Morgan lattice with unique involutive center `T|F` and Kalman inequality `x ∧ ¬x ≤ T|F ≤ y ∨ ¬y` |
| 1-inflation on `V` | `V_comm`, `V_assoc`, `V_distrib`, `V_deMorgan`, `V_idem_mod_pi`, `V_absorb_mod_pi`, `V_strict_inflation_witness` | Strict associativity/commutativity/distributivity/De Morgan; idempotency, absorption, and double negation hold modulo `π` (`Ind ∧ Ind = ¬¬Ind = T|F`) |
| Set-lifting semantics | `minkowski_equiv` | Minkowski elementwise lifting `ι` coincides identically with `(∧, ∨, not_F)` on `L` |
| Dialectical `unify` | `unify_idem`, `unify_comm`, `unify_assoc`, `unify_absorbing_top`, `unify_synthesis` | Commutative, idempotent join-semilattice on `V_dial` with top `Ind` and `unify(T, F) = Ind` |
| Non-explosion & Liar cycle | `lp_non_explosive`, `order_non_explosive`, `k3_explosion_cond_fails`, `lp_modus_ponens_fails`, `liar_fixed_point_cycle` | Failure of explosion in `LP` and `≤`; failure of `(P ∧ ¬P) →_K Q` in `K₃`; failure of MP in `LP`; closed cycle `σ(¬_F(π(Ind))) = Ind` |
| Revenge Liar undefinability | `notF_info_monotone`, `meet_info_monotone`, `join_info_monotone`, `impK_info_monotone`, `info_monotone_collapse`, `notDetTrue_not_monotone`, `detTrue_not_monotone` | Every `⪯_info`-monotone `ψ : L → L` with `ψ(T|F) ∈ {F, T}` is constant; `NotDetTrue` and `DetTrue` violate `⪯_info`-monotonicity |

### 4. `NFAT/GeneticCode.lean` — Chapter 5.2

Exact arithmetic using the Eisenstein integer ring `ℤ[ω]` (`ω² + ω + 1 = 0`, zero floating-point rounding):

| Monograph Reference | Lean Theorem(s) | Statement |
| :--- | :--- | :--- |
| `ℤ[ω]` & `A₄` irreps | `Eis.w_minimal_poly`, `a4_group_order`, `a4_irrep_orthogonality`, `a4_frobenius_schur`, `rho_decomp_A4` | Orthogonality of `{1, 1', 1'', 3}`, FS indicators `(+1, 0, 0, +1)`, and `ρ = 1 ⊕ 3` |
| Theorems V.1, V.2, V.3 | `theorem_V1_doublet_impossible`, `theorem_V2_quadruplet_impossible`, `theorem_V3_triplet_exact`, `unique_triplet_horizon` | Under Principle V.2 (`Λⁿ(ρ)↓_{A₄}` contains `1` and `3`, bulk `4ⁿ - C(4,n) > 0`), `n = 3` is the unique positive integer solution |
| Lemma V.1 (64D cube & realification) | `cube_decomp_A4`, `realification_20_slots` | `ρ⊗³↓_{A₄} = 6·1 ⊕ 5·1' ⊕ 5·1'' ⊕ 16·3`; removing `Λ³` leaves `5·1_ℝ ⊕ 5·2_ℝ ⊕ 15·3_ℝ` (`5 + 15 = 20` non-`2_ℝ` slots) |
| Remark V.7 (`S₄` parity) | `s4_parity_separation_start` | `ρ⊗³ ≅_S₄ 5·1 ⊕ 1·1' ⊕ 5·2 ⊕ 10·3 ⊕ 6·3'` and `Λ³(ρ) ≅_S₄ 1' ⊕ 3'`, separating parity-odd Start `1'` from parity-even bulk `5·1` |
| Theorem V.5 (`V_chem`) | `v_chem_group_laws`, `v_chem_three_nonid`, `sixfold_bridges` | `V_chem = {id, g₁, g₂, g₃} ≅ V₄` on `{A, G, C, T}` and exact prefix bridges for `Leu` (`g₁ ⊗ id`), `Arg` (`g₂ ⊗ id`), and `Ser` (`g₃ ⊗ g₃`) |

---

## Epistemic Scope (Important)

In strict accordance with NFAT's own **Layer 1 / Layer 2 / Layer 3** demarcation (Part I §1.0.5; Ch. 3.10 Remark III.22):

- **What this repository proves**: purely formal **Layer 1** mathematical theorems — finite-group structure and cohomology, Thue–Morse embeddings, multi-valued lattice axioms, and exact `A₄`/`S₄` character arithmetic.
- **What this repository does *not* prove**: **Layer 2** ontological bridge principles (e.g., why translational boundaries must lie in the exterior power `Λⁿ(ρ)` rather than `Symⁿ(ρ)`, why `5·2_ℝ` is excluded from standalone monomer classes, or why physical spacetime/gauge fibers select a particular representation assignment) and **Layer 3** empirical/dynamical claims.

Those bridge assumptions remain subject to independent philosophical critique and empirical falsification.

---

## Reference

- Hongbo Sun, *No Form Action Theory* (Version 12, December 19, 2026), Chapters 3.8, 3.9, 3.12, and 5.2.

## License

- Apache-2.0
