# No Form Action Theory (NFAT)
[![DOI](https://zenodo.org/badge/github/1144888605.svg)](https://doi.org/10.5281/zenodo.25643843)

**Version 12 — December 19, 2026 | Author: Hongbo Sun**

A systematic metaphysical research program—accompanied by formal verification, empirical audit scripts, and computational prototypes—exploring an operational ontology grounded in **Form** and **No Form**, the **Ontological Tensor-Group** ($\mathcal{TG} \cong S_4$), and the indivisible triad of **Isolation** ($I$), **Motive Force** ($D$), and **Manifestation** ($M$).

> 📄 **Full Monograph**: [`No Form Action Theory(Version 12).pdf`](./No%20Form%20Action%20Theory(Version%2012).pdf) *(consider renaming to `NFAT_v12.pdf` for cleaner URLs)*

---

## Repository Map

| Path | Purpose | Contents |
| :--- | :--- | :--- |
| `NFAT_v12.pdf` | Primary monograph (730 pp.) | Full philosophical, logical, mathematical, physical, biological, and consciousness framework (Version 12) |
| [`lean_verify/`](./lean_verify) | Formal verification | *\[List your Lean 4 files/theorems here, e.g., `S4` uniqueness, Isolation Logic axioms, and build command `lake build`\]* |
| [`python_verify/`](./python_verify) | Empirical & numerical audits | *\[List verification scripts here, e.g., `test_vchem_6fold.py` — 35 genetic codes audit vs. live NCBI `gc.prt`\]* |
| [`app/`](./app) | Computational prototypes | *\[List apps/tools here, e.g., `isolation_logic.py` (two-stratum 4-valued logic), `nfat_hypothesis_generator.py` v0.2\]* |

---

## Core Idea (In Two Minutes)

Contemporary sciences operate on domain-specific postulates (quantum superposition, Standard Model gauge symmetries, ZFC axioms). Rather than replacing empirical science, NFAT proposes a **First Philosophy** structured around two foundational dimensions—**Form** and **No Form**—whose coupling generates three indivisible operational actions:

1. **Manifestation ($M$)** — enables form and essence to be presented, perceived, or understood (associated with presence, transparency, and consciousness).
2. **Isolation ($I$)** — establishes boundaries, individuals, and conceptual distinctions (associated with entity, structure, and logical certainty).
3. **Motive Force ($D$)** — drives change, generation, and transformation (associated with causality, freedom, energy, and dynamics).

Algebraically, these three actions plus zero-determinacy No Form ($e$) close into the Klein four-group $V_4$, whose faithful dynamical automorphism group $S_3 = \mathrm{Aut}(V_4)$ yields the unique minimal semidirect extension $\mathcal{TG} = V_4 \rtimes S_3 \cong S_4$.

If Aristotle systematized *form*, NFAT attempts to make *no form* operationally tractable—engaging historical engagements across West and East, from Anaximander, Plotinus, Kant, Schelling, and Heidegger to Laozi, Wang Bi, and Nāgārjuna.

---

## Epistemic Stratification & Falsifiability

To keep pure mathematics cleanly separated from bridge assumptions and open empirical questions, claims across this repository are explicitly tagged across three layers:

- **Layer 1 (Strict Algebraic / Logical Theorems)** — parameter-free finite-group, Lie-algebraic, and lattice-theoretic deductions (e.g., $\mathcal{TG} \cong S_4$, $\mathbf{3}\downarrow_{V_4} = \mathbf{1}_a\oplus\mathbf{1}_b\oplus\mathbf{1}_c$, Isolation Logic algebraic laws).
- **Layer 2 (Explicit Bridge Principles)** — ontological mappings connecting Layer 1 structures to spacetime, gauge theory, molecular coding, and cognition.
- **Layer 3 (Open Problems & Empirical Tests)** — quantitative calculations and falsifiable predictions open to refutation.

### Notable Retractions & Live Audit Status

In keeping with falsificationist discipline, failed hypotheses and open discrepancies are preserved transparently rather than erased:

- **Retracted (Ch. 5.3)**: The $A_5$ regular-dodecahedron attractor hypothesis for the 20 amino acids failed PCA physicochemical testing (minimum angle $0.68^\circ$ vs. $41.81^\circ$, Procrustes RMS $69.3^\circ$, ARI $\approx 0$).
- **Retracted (Ch. 3.11)**: Earlier reflection-positivity reconstruction chain withdrawn with an explicit $6\times 6$ counterexample matrix ($\lambda_{\min} = -0.1235 < 0$).
- **Corrected (Ch. 3.14.8)**: Earlier single-qubit $S^1$ no-go theorem withdrawn and replaced with an explicit classical regional-POVM simulation $\psi(x) = \sqrt{\pi\sin x}$.
- **Open (Ch. 4.2 / Ch. 4.9)**: One-loop Standard Model running from $\sin^2\theta_W(\Lambda_{\mathrm{dec}}) = 3/8$ leaves a threshold gap ($\Delta\alpha_{\mathrm{em}}^{-1} \approx +7.0$ at 1-loop, $+7.6$ at 2-loop); cosmological baseline $(V_M)^{-\alpha_U^{-1}} \approx 9.91\times 10^{-126}$ differs from $\rho_\Lambda^{\mathrm{obs}}/M_{\mathrm{Pl}}^4 \approx 1.13\times 10^{-123}$ by a factor of $\approx 1.14\times 10^2$.
- **Boundary-Refined (Ch. 5.2)**: Across 35 audited natural and synthetic genetic codes (`python_verify/`), `#6-fold > 3` has `0/35` violations and Standard-Code alignment hits $p = 0.0365\text{–}0.0394$ under $8\times 8$ box nulls, while Table 13 exhibits a $g_1$ axis collision (`Gly, Leu`) and natural cross-box reassignments are driven primarily by $d_H = 1$ mutation accessibility ($p = 0.00779$).

---

## AI Co-Creation Disclosure

As documented in Section 1.0.6 of the monograph, the foundational metaphysics (Form / No Form two-dimensional framework, $I\text{–}D\text{–}M$ trinity, Isolation Logic, Logic of Identity) was originated by the human author. Large Language Models assisted with high-dimensional structural search, formalization, and auditing, subject to human review and Layer 1–3 demarcation.

---

## Quick Start

```bash
git clone https://github.com/noformact/No-Form-Action-Theory.git
cd No-Form-Action-Theory
# Add exact commands for lean_verify/, python_verify/, and app/
```

---

## Citation & License

- **Author**: Hongbo Sun (2026), *No Form Action Theory*, Version 12 (December 19, 2026).
- **License**: *\[Add a `LICENSE` file — e.g., MIT/Apache-2.0 for code, CC BY 4.0 for the monograph PDF\]*.
