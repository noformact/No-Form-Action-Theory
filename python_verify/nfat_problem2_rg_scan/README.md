# NFAT Problem 2 Two-Loop RG Threshold Scan (`nfat_problem2_rg_scan.py`)

A zero-dependency Python numerical search script accompanying **Chapter 4.9 (Problem 2 & Remark IV.125)** of *No Form Action Theory (NFAT)* by Hongbo Sun (Version 12 / Version 13 revision).

It implements the general **Machacek–Vaughn (1983) two-loop gauge $\beta$-function equations** with coupled top-Yukawa evolution and systematically tests whether **proton-decay-safe** threshold spectra (strictly excluding $\mathrm{SU}(5)/\mathrm{SO}(10)$ dimension-6 leptoquark gauge bosons) can reconcile NFAT's parameter-free bare decoupling boundary with PDG 2024 $\overline{\mathrm{MS}}$ electroweak and strong couplings at $M_Z$.

---

## Target Boundary Conditions & Inputs

From NFAT Chapters 4.2 and 4.9 (Conjecture IV.1, Theorem IV.18, Proposition IV.8):

$$
V_D = 2\sqrt{2}\pi \approx 8.8858, \qquad V_I = 8\pi^2 \approx 78.9568,
$$

$$
\Lambda_{\mathrm{dec}} = M_{\mathrm{Pl}}\, e^{-V_D} \approx 1.689 \times 10^{15}\text{ GeV} \quad (M_{\mathrm{Pl}} = 1.2209 \times 10^{19}\text{ GeV}),
$$

$$
\alpha_U^{-1}(\Lambda_{\mathrm{dec}}) = \frac{V_I + V_D}{2} = 4\pi^2 + \sqrt{2}\pi \approx 43.9213, \qquad \sin^2\theta_W(\Lambda_{\mathrm{dec}}) = \frac{3}{8} = 0.37500, \qquad \alpha_{\mathrm{em}}^{-1}(\Lambda_{\mathrm{dec}}) = \frac{8}{3}\alpha_U^{-1} \approx 117.1235.
$$

Low-energy $\overline{\mathrm{MS}}$ inputs at $M_Z = 91.1876\text{ GeV}$ (PDG 2024):
- $\alpha_{\mathrm{em}}^{-1}(M_Z) = 127.955$, $\sin^2\theta_W(M_Z) = 0.23122$, $\alpha_3(M_Z) = 0.1180$
- GUT-normalized inverse couplings: $\alpha_1^{-1}(M_Z) = 59.0215$, $\alpha_2^{-1}(M_Z) = 29.5858$, $\alpha_3^{-1}(M_Z) = 8.4746$
- Effective top Yukawa input: $y_t(M_Z) = 0.985$ (evolves to $y_t(\Lambda_{\mathrm{dec}}) = 0.477$)

---

## What the Script Tests

On startup, `verify_beta_engine()` asserts exact agreement (to $<10^{-12}$) between the general Machacek–Vaughn accumulator and textbook rational one- and two-loop coefficients for the Standard Model ($b_i = (\frac{41}{10}, -\frac{19}{6}, -7)$ and all 9 entries of $B_{ij}$) as well as minimal Left–Right models. It then executes four scans:

1. **SM Desert Baseline & Floating $\Lambda_{\mathrm{dec}}$**  
   Compares one-loop and two-loop SM running to $\Lambda_{\mathrm{dec}}$ and checks whether floating $\Lambda_{\mathrm{dec}}$ alone in the pure SM desert can hit both $\alpha_U^{-1} = 43.9213$ and $\sin^2\theta_W = 3/8$.
2. **Regime A — Sub-$\Lambda_{\mathrm{dec}}$ Scalars & Vector-Like Fermions Only (Two-Loop No-Go Scan)**  
   Scans 1,710 one- and two-species combinations across twelve proton-decay-safe representations ($H', T_L, T_Y, S_e, S_{e2}, O_8, S_u, S_d, L_V, E_V, U_V, D_V$) over $M_X \in [10^3, 10^{14}]\text{ GeV}$.
3. **Regime B — Super-$\Lambda_{\mathrm{dec}}$ Hall (1981) UV Threshold Matching ($M_X \in (\Lambda_{\mathrm{dec}}, M_{\mathrm{Pl}}]$)**  
   Solves the coupled three-threshold system (two heavy states above $\Lambda_{\mathrm{dec}}$ plus one sub-$\Lambda_{\mathrm{dec}}$ $\mathrm{SU}(2)_L$ multiplet) via exact $3\times 3$ linear inversion followed by damped two-loop fixed-point refinement. Uses exact forward/backward EFT-to-UV running (`run_uv_hall_matching()`).
4. **Regime C — Proton-Decay-Safe Non-Abelian $\mathrm{SU}(2)_R$ Below $\Lambda_{\mathrm{dec}}$ (Two-Loop Left–Right Models)**  
   Evolves six minimal scalar sectors of $\mathrm{SU}(3)_C \times \mathrm{SU}(2)_L \times \mathrm{SU}(2)_R \times \mathrm{U}(1)_{B-L}$ (zero leptoquarks; exact tree-level matching $\alpha_1^{-1} = \frac{3}{5}\alpha_{2R}^{-1} + \frac{2}{5}\alpha_{BL}^{-1}$ at $M_{W_R}$), both without D-parity (bisecting $\alpha_{2R}^{-1}(M_{W_R})$ with a Landau-pole-safe upper bracket) and with exact D-parity ($g_{2R} = g_{2L}$), then runs **backward** from $(\alpha_{BL}^{-1}, \alpha_{2L}^{-1}, \alpha_{2R}^{-1}) = (\alpha_U^{-1}, \alpha_U^{-1}, \alpha_U^{-1})$ at $\Lambda_{\mathrm{dec}}$ to predict $\alpha_{\mathrm{em}}^{-1}(M_Z)$ and $\sin^2\theta_W(M_Z)$. Also prints a one-loop estimate for a chiral-color axigluon $G' \sim (\mathbf{8}, \mathbf{1}, 0)$ closing the residual $\alpha_3^{-1}$ offset.

---

## Quick Start

**Requirements**: Python 3.9+ (3.10+ recommended), standard library only — zero external dependencies.

```bash
python nfat_problem2_rg_scan.py
```

### Summary of Verified Results

| Benchmark / Regime | Scale | Result at $\Lambda_{\mathrm{dec}}$ | Back-run to $M_Z$ / Status |
| :--- | :---: | :---: | :--- |
| **SM 1-loop desert** | — | $\alpha_{\mathrm{em}}^{-1}=110.127$, $\sin^2\theta_W=0.40846$ | Gap $+6.996$ |
| **SM 2-loop desert** | — | $\alpha_{\mathrm{em}}^{-1}=109.531$, $\sin^2\theta_W=0.40825$ | Gap $+7.592$ ($\delta_i^{\mathrm{req}} = (+5.032, -0.795, +0.969)$) |
| **Floating $\Lambda_{\mathrm{dec}}$** | $1.09\times 10^{13}\text{ GeV}$ | $\alpha_1^{-1}=\alpha_2^{-1}=42.202$, $\alpha_{\mathrm{em}}^{-1}=112.538$ | $\sin^2\theta_W=3/8$, but still $+4.585$ short |
| **Regime A** (1,710 runs, $< \Lambda_{\mathrm{dec}}$) | $[10^3, 10^{14}]\text{ GeV}$ | Max $\alpha_{\mathrm{em}}^{-1}=109.531$ | **0 solutions** (strict two-loop No-Go) |
| **Regime B** (Hall UV, $> \Lambda_{\mathrm{dec}}$) | $5\times 10^{16}\text{–}1.5\times 10^{18}\text{ GeV}$ | $\alpha_1^{-1}=\alpha_2^{-1}=\alpha_3^{-1}=43.92$ | **5 exact solutions** (all require exotic $E_{2V}$, $|Y/2|=2$) |
| **Regime C: `LR-sym-χ`** [D-parity] | $M_{W_R}=4.27\times 10^{11}\text{ GeV}$ | $(43.96, 44.26, 44.26, 42.95)$ | $\alpha_{\mathrm{em}}^{-1}=127.26$, $\sin^2\theta_W=0.22984$ |
| **Regime C: `LR-sym-2Φ`** [D-parity] | $M_{W_R}=4.27\times 10^{11}\text{ GeV}$ | $(43.96, 43.80, 43.80, 42.95)$ | $\alpha_{\mathrm{em}}^{-1}=128.17$, $\sin^2\theta_W=0.23177$ (**>97% closed**) |
| **Regime C: `LR-sym-Δ`** [D-parity] | $M_{W_R}=4.36\times 10^{10}\text{ GeV}$ | $(43.20, 43.21, 43.21, 42.95)$ | $\alpha_{\mathrm{em}}^{-1}=129.85$, $\sin^2\theta_W=0.23332$ (4-coupling spread $0.26$) |
| **Experimental ($\overline{\mathrm{MS}}$, PDG 2024)** | — | Target: $\alpha_U^{-1}=43.9213$, $\sin^2\theta_W=3/8$ | $\alpha_{\mathrm{em}}^{-1}=127.955$, $\sin^2\theta_W=0.23122$ |

### Expected Terminal Output

```text
[OK] General Machacek-Vaughn (1983) two-loop beta engine passed exact SM and LR checks.

=== 1. SM Desert Baseline & Floating Λ_dec Test ===
Target NFAT boundary (Λ_dec = 1.689e+15 GeV): α_U^-1 = 43.9213, α_em^-1 = 117.1235, sin²θ_W = 0.37500
SM 1-loop (Λ_dec): α1^-1=39.087, α2^-1=44.983, α3^-1=42.510 | α_em^-1=110.127 (gap +6.996), sin²θ_W=0.40846
SM 2-loop (Λ_dec): α1^-1=38.889, α2^-1=44.716, α3^-1=42.952 | α_em^-1=109.531 (gap +7.592), sin²θ_W=0.40825, y_t=0.477
Required 2-loop shifts δ_i^req = α_U^-1 - α_i^-1(SM): δ1=+5.032, δ2=-0.795, δ3=+0.969
Floating Λ_dec (α1=α2, sin²θ_W=3/8): μ=1.09e+13 GeV, α1^-1=α2^-1=42.202, α_em^-1=112.538 (remaining gap +4.585)
Floating Λ_dec (α_em^-1=117.12):     μ=5.10e+09 GeV, sin²θ_W=0.3277 (far from 0.3750)

=== 2. Regime A: Sub-Λ_dec Scalars & Vector-Like Fermions Only (Two-Loop No-Go Scan) ===
Total 2-loop configurations scanned: 1710 (1- and 2-species, [1 TeV, 1e14 GeV])
Closed solutions: 0  |  Max attained α_em^-1(Λ_dec) = 109.531 (O_8@1e+14 GeV)
Conclusion: Strict No-Go -- scalars and vector-like fermions satisfy Δb_i ≥ 0, which only screens α_em^-1 downward below Λ_dec and cannot close the +7.6 gap.

=== 3. Regime B: Heavy Thresholds M_X ∈ (Λ_dec, M_Pl] (Hall 1981 Two-Loop UV Matching) ===
Exact 2-loop solutions (α1^-1 = α2^-1 = α3^-1 = 43.92 ± 0.05): 5
  2xE_2V@5.11e+16 + 2xU_V@1.39e+17 + W_V(1,3,0)@4.45e+13 GeV -> α=(43.92,43.92,43.92), α_em^-1=117.12, sin²θ_W=0.3750, err=0.0000
  2xE_2V@5.11e+16 + 2xU_V@1.39e+17 + T_L(1,3,0)@1.15e+09 GeV -> α=(43.92,43.92,43.92), α_em^-1=117.12, sin²θ_W=0.3750, err=0.0000
  E_2V(1)@1.54e+18 + 2xU_V@1.39e+17 + W_V(1,3,0)@4.45e+13 GeV -> α=(43.92,43.92,43.92), α_em^-1=117.12, sin²θ_W=0.3750, err=0.0000
  E_2V(1)@1.54e+18 + 2xU_V@1.39e+17 + T_L(1,3,0)@1.16e+09 GeV -> α=(43.92,43.92,43.92), α_em^-1=117.12, sin²θ_W=0.3750, err=0.0000
  2xE_2V@2.01e+17 + Q_V(1)@1.38e+17 + W_V(1,3,0)@6.15e+10 GeV -> α=(43.92,43.92,43.92), α_em^-1=117.12, sin²θ_W=0.3750, err=0.0000
Note: Exact mathematical solutions exist, but all rely on exotic |Y/2| = 2 states (E_2V) plus extra colored multiplicities (2xU_V or Q_V), and unify only under backward UV extrapolation to Λ_dec.

=== 4. Regime C: Proton-Decay-Safe Non-Abelian Group Below Λ_dec (Two-Loop Left-Right SU(2)_R) ===
  LR-min    (1Φ + 1χ_R) [no D-parity] @ M_WR = 4.27e+11 GeV:
      Λ_dec: αBL^-1=44.27, α2L^-1=44.49, α2R^-1=44.27, α3^-1=42.95 | α_em^-1=118.28, sin²θ_W=0.3761 (max_err=0.565)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=126.81 (exp. 127.96), sin²θ_W(M_Z)=0.22888 (exp. 0.23122)
  LR-seesaw (1Φ + 1Δ_R) [no D-parity] @ M_WR = 4.36e+10 GeV:
      Λ_dec: αBL^-1=44.29, α2L^-1=44.42, α2R^-1=44.29, α3^-1=42.95 | α_em^-1=118.24, sin²θ_W=0.3757 (max_err=0.501)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=126.84 (exp. 127.96), sin²θ_W(M_Z)=0.22931 (exp. 0.23122)
  LR-sym-χ  (1Φ + 1χ_L + 1χ_R) [exact D-parity] @ M_WR = 4.27e+11 GeV:
      Λ_dec: αBL^-1=43.96, α2L^-1=44.26, α2R^-1=44.26, α3^-1=42.95 | α_em^-1=117.82, sin²θ_W=0.3756 (max_err=0.338)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=127.26 (exp. 127.96), sin²θ_W(M_Z)=0.22984 (exp. 0.23122)
  LR-sym-2Φ (2Φ + 1χ_L + 1χ_R) [exact D-parity] @ M_WR = 4.27e+11 GeV:
      Λ_dec: αBL^-1=43.96, α2L^-1=43.80, α2R^-1=43.80, α3^-1=42.95 | α_em^-1=116.91, sin²θ_W=0.3747 (max_err=0.120)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=128.17 (exp. 127.96), sin²θ_W(M_Z)=0.23177 (exp. 0.23122)
  LR-sym-Δ  (1Φ + 1Δ_L + 1Δ_R) [exact D-parity] @ M_WR = 4.36e+10 GeV:
      Λ_dec: αBL^-1=43.20, α2L^-1=43.21, α2R^-1=43.21, α3^-1=42.95 | α_em^-1=115.22, sin²θ_W=0.3750 (max_err=0.721)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=129.85 (exp. 127.96), sin²θ_W(M_Z)=0.23332 (exp. 0.23122)
  LR-sym-2ΦΔ(2Φ + 1Δ_L + 1Δ_R) [exact D-parity] @ M_WR = 6.37e+10 GeV:
      Λ_dec: αBL^-1=42.73, α2L^-1=42.70, α2R^-1=42.70, α3^-1=42.95 | α_em^-1=113.88, sin²θ_W=0.3749 (max_err=1.223)
      Back-run from α_U^-1 -> α_em^-1(M_Z)=131.18 (exp. 127.96), sin²θ_W(M_Z)=0.23482 (exp. 0.23122)

  [Note: strong-coupling α3^-1 shift] from 42.95 -> 43.92 (δ3=+0.97):
      Chiral-color axigluon G'~(8,1,0) [Δb3=-10] at M_G' ≈ 9.19e+14 GeV closes α3^-1
      (Caveat: diagonal embedding sets α_3L^-1 = α_3R^-1 = α_3^-1 / 2 ≈ 22.0, still off by a factor of 2 from α_U^-1.)
```

*(Note: tiny last-digit differences of `±0.01` in Regime B/C or `O_8` tie-breaking are not expected across standard IEEE 754 Python builds.)*

---

## Key Caveats & Modeling Assumptions

- **Yukawa & Matching Precision**: Gauge couplings evolve at full two-loop order (`Machacek–Vaughn 1983`), coupled to a **one-loop** top-Yukawa RGE using an effective $\overline{\mathrm{MS}}$ input $y_t(M_Z) = 0.985$ (without a separate $m_t$ decoupling step). Above $M_{W_R}$, the LR sector uses a single custodial quark Yukawa ($y_t = y_b$ limit; $\mathcal{O}(0.02)$ impact on $\alpha_i^{-1}$).
- **Degenerate Thresholds**: Scalar components inside each multiplet ($2\Phi$, $\chi_L/\chi_R$, $\Delta_L/\Delta_R$) are treated as degenerate at $M_{W_R}$; finite one-loop threshold constants at $M_{W_R}$ and $M_X$ are omitted.
- **Structural Tension with NFAT Chapter 4.2**: Current Chapter 4.2 (Theorem IV.12) assigns right-handed fermions strictly to the abelian pair $\mathbf{1}_R \oplus \mathbf{1}'_R$ ($\mathrm{U}(1)_\chi$), excluding $W_R^\pm$. Adopting Regime C (`LR-sym-2Φ`) therefore requires reconciling an intermediate D-parity $\mathrm{SU}(2)_R$ phase above $4.27\times 10^{11}\text{ GeV}$ with Theorem IV.12 (as well as $V_I$ in §4.9.2 and $\mathrm{GL}(4)_{\mathrm{spin}}$ in Ch. 8.4), and separately resolving the residual $\delta_3^{\mathrm{req}} = +0.97$ ($2.2\%$) strong-coupling offset.

---

## Code Structure

| Function / Class | Purpose |
| :--- | :--- |
| `SMField`, `LRField` | Immutable representation descriptors for $\mathrm{U}(1)_1\times\mathrm{SU}(2)_L\times\mathrm{SU}(3)_C$ and $\mathrm{U}(1)_{B-L}\times\mathrm{SU}(2)_L\times\mathrm{SU}(2)_R\times\mathrm{SU}(3)_C$ |
| `compute_sm_betas`, `compute_lr_betas` | General Machacek–Vaughn one- and two-loop gauge $\beta$-coefficient calculators |
| `verify_beta_engine` | Startup assertion against exact textbook SM and LR rational coefficients |
| `rk4_integrate` | Fixed-step 4th-order Runge–Kutta integrator with perturbativity cap ($g_i \le \sqrt{4\pi}$) |
| `run_sm_piecewise` | Piecewise two-loop SM evolution across arbitrary sub-$\Lambda_{\mathrm{dec}}$ thresholds |
| `run_uv_hall_matching` | Forward/backward two-loop Hall (1981) UV matching above $\Lambda_{\mathrm{dec}}$ |
| `section1_baseline` … `section4_regime_c_left_right` | Execute the four numerical experiments and print formatted summaries |

---

## References

- M. E. Machacek and M. T. Vaughn, *Two-loop renormalization group equations in a general quantum field theory (I). Wave function renormalization*, *Nucl. Phys. B* **222**, 83–103 (1983).
- L. J. Hall, *Grand unification of effective gauge theories*, *Nucl. Phys. B* **178**, 75 (1981).
- R. N. Mohapatra and G. Senjanović, *Neutrino masses and mixings in gauge models with spontaneous parity violation*, *Phys. Rev. D* **23**, 165 (1981).
- Particle Data Group (PDG 2024), *Review of Particle Physics*, *Phys. Rev. D* **110**, 030001 (2024).
- Hongbo Sun, *No Form Action Theory* (Version 12, December 19, 2026), Chapter 4.9 (*The Universal Impedance*), Problem 2 & Remark IV.125.

## License
- Apache-2.0