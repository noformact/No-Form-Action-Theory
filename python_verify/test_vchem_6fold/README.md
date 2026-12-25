# `test_vchem_6fold.py` — Empirical Audit of $V_{\mathrm{chem}}$ and 6-Fold Degeneracy

A zero-dependency Python script for testing **Theorem V.5** of *No Form Action Theory (NFAT)* (Hongbo Sun, Version 12, December 19, 2026, Chapter 5.2):

> *Does the alignment between the nucleobase Klein four-group $V_{\mathrm{chem}} = \{\mathrm{id}, g_1, g_2, g_3\}$ and the three six-fold degenerate amino acids in the Standard Genetic Code (Leu, Arg, Ser) reflect a strong structural constraint, or a small-sample coincidence?*

The script pulls the live NCBI genetic code table registry (`gc.prt`), merges additional literature-documented natural and synthetic recoded genomes (**35 codes total**), and executes **four complementary tests** including realistic $8\times 8$ codon-box null models and a Hamming-distance ($d_H = 1$) confounding control.

---

## Mathematical Setup

On the RNA alphabet $\mathcal{B} = \{\mathrm{U}, \mathrm{C}, \mathrm{A}, \mathrm{G}\}$, the three mutually orthogonal biochemical involutions generate $V_{\mathrm{chem}} \cong \mathbb{Z}_2 \times \mathbb{Z}_2$:

| Element | Biochemical Partition | Disjoint Cycles |
| :--- | :--- | :--- |
| `id` | Identity | $(\mathrm{U})(\mathrm{C})(\mathrm{A})(\mathrm{G})$ |
| `g1` | Ring geometry: purine vs. pyrimidine (IUPAC R/Y, transition) | $(\mathrm{A}\ \mathrm{G})(\mathrm{C}\ \mathrm{U})$ |
| `g2` | Major-groove polarity: amino vs. keto (IUPAC M/K) | $(\mathrm{A}\ \mathrm{C})(\mathrm{G}\ \mathrm{U})$ |
| `g3` | Pairing enthalpy: strong vs. weak (IUPAC S/W) | $(\mathrm{A}\ \mathrm{U})(\mathrm{G}\ \mathrm{C})$ |

For any pair of dinucleotide prefixes $(p_1, p_2) \in \mathcal{B}^2$, `prefix_op(p1, p2)` yields a unique operator $(h_1, h_2) \in V_{\mathrm{chem}} \times V_{\mathrm{chem}}$ classified into:
- **`pos1_only`** / **`pos2_only`** ($d_H = 1$): pure-Klein single-base step, e.g., Leu (`CU ↔ UU`: `(g1, id)`), Arg (`CG ↔ AG`: `(g2, id)`).
- **`diagonal`** ($d_H = 2$): pure-Klein dual-position step $(g_k, g_k)$, e.g., Ser (`UC ↔ AG`: `(g3, g3)`).
- **`mixed`** ($d_H = 2$): $(g_j, g_k)$ with $j \neq k$ — **not** aligned to a single Klein axis.

---

## Data Sources (35 Total Codes)

1. **NCBI Genetic Codes (`gc.prt`)** — fetched live from `https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt` (**27 tables** on live fetch, including Tables 1–6, 9–16, 21–33). A verified INSDC/NCBI snapshot is embedded as an automatic fallback.
2. **Additional natural codes from literature** (never overwriting an ID already adopted in live `gc.prt`):
   - Tables **34–37** (*Enterosoma*, *Peptacetobacter*, *Anaerococcus/Onthovivens*, *Absconditabacterales*) — Shulgina & Eddy (2021), *eLife* 10:e71402.
   - Table **32** (*Balanophoraceae* plastid, fallback if absent from older local `gc.prt`) — Su et al. (2019), *PNAS*.
   - **`Pyl`** — unconditional archaeal `UAG → O` (pyrrolysine) code — Kivenson et al. (2025), *Science* 390:6775.
3. **Synthetic recoded *E. coli* strains** (unassigned/deleted codons encoded as `'-'`):
   - **`C321.ΔA`** (63 codons: `UAG` deleted; 61 sense + 2 stop) — Lajoie et al. (2013).
   - **`Syn61Δ3`** (61 codons: `UCA, UCG, UAG` deleted; 59 sense + 2 stop) — Fredens et al. (2019); Robertson et al. (2021).
   - **`Syn57`** (57 codons: `UCU, UCC, UCA, UCG, GCA, GCG, UAG` deleted; 55 sense + 2 stop) — Robertson et al. (2025), *Science*.

---

## Quick Start

**Requirements**: Python 3.9+ (standard library only — no third-party packages required).

```bash
# Fetch live NCBI gc.prt + literature/synthetic tables (200,000 MC trials)
python test_vchem_6fold.py

# Offline mode (use embedded verified snapshot only)
python test_vchem_6fold.py --offline

# Local gc.prt file with custom Monte Carlo trial count
python test_vchem_6fold.py --file gc.prt --trials 500000
```

### CLI Options

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--offline` | `False` | Skip HTTP fetch and use the embedded INSDC/NCBI snapshot. |
| `--file PATH` | `None` | Parse a local NCBI ASN.1 `gc.prt` file instead of fetching remotely. |
| `--trials N` | `200000` | Number of Monte Carlo trials for the `8 × 8` box null models (fixed seed `42`). |

---

## Summary of Verified Results (Live NCBI Run, 35 Codes)

### Test 1 — Complete Variant Code Audit (Theorem V.5)

- **Strict `#6-fold > 3` cap violations**: **`0 / 35`**.
- **6-fold Klein-axis collisions**: **`1`** — **Table 13 (*Ascidian Mitochondrial*)** contains three strict 6-fold amino acids (`Gly, Leu, Ser`) in which **both `Gly` (`GG ↔ AG`) and `Leu` (`CU ↔ UU`) share `g1 × id`**, leaving `g2` unused (`Pure/Dist = Y/N`).
- **Derived multi-box pairs using `mixed (g_j, g_k)` ($j \neq k$) operators**: **`4`**
  - Table 3 (*Yeast Mito*): `Thr(8)` `AC ↔ CU` uses `('g2', 'g1')`
  - Table 16 (*Chlorophycean Mito*): `Leu(7)` `CU ↔ UA` uses `('g1', 'g3')`
  - Table 22 (*Scenedesmus Mito*): `Leu(7)` `CU ↔ UA` uses `('g1', 'g3')`
  - Table 26 (*Pachysolen tannophilus*): `Ala(5)` `CU ↔ GC` uses `('g3', 'g1')`

### Test 2 — Null-Model Significance of Standard Code (`Leu:g1, Arg:g2, Ser:g3`)

**Standard-code $8 \times 8$ landscape** (8 four-fold boxes × 8 split boxes = 64 pairs):
- `pos1_only`: `8/64`, `pos2_only`: `12/64`, `diagonal`: `16/64`, `mixed`: `28/64` (`pure-Klein = 36/64 = 0.562`).
- `d_H = 1`: `20/64`; `d_H = 2`: `44/64`.
- Exact `(S/W, S/W)` pairing-enthalpy parity preserved at both positions 1 and 2: `8/64` (includes `Ser: UC ↔ AG`).

| Null Model | All 3 Pure-Klein | Pure-Klein & Distinct `{g1, g2, g3}` | `2×dH=1 + 1×diag`, Distinct\* | $\ge 1$ S/W-Preserving Pair |
| :--- | :---: | :---: | :---: | :---: |
| **A**: Abstract 15 non-identity ops (exact, $\binom{15}{3}=455$) | `0.1846` (`84/455`) | `0.0593` (`27/455`) | `0.0264` (`12/455`)\*\* | — |
| **B1**: 3 distinct 4-boxes × 3 split-boxes (sharing allowed) | `0.1746` | **`0.0365`** | `0.0148` | `0.3359` |
| **B2**: 3 distinct 4-boxes × 3 distinct split-boxes | `0.1821` | **`0.0372`** | `0.0148` | `0.3385` |
| **B3**: 3 distinct 4-boxes × 3 distinct sense doublets (12 total) | `0.1768` | **`0.0394`** | `0.0168` | `0.3862` |

- Conditional on `d_H = (1, 1, 2)` in the abstract operator space: $P(\text{distinct } \{g_1, g_2, g_3\}) = 4/45 \approx 0.0889$.
- \* Post-hoc sub-pattern (listed for completeness; guard against multiple-testing bias).
- \*\* Exact count is `12/455 ≈ 0.0264` ($3$ choices for the diagonal axis $\times\ 2\times 2$ choices of `pos1_only` vs. `pos2_only` for the two $d_H = 1$ axes). *Note: the current print label in `test_vchem_6fold.py` displays `(6/455)` as a string typo while printing the correct numeric value `0.0264`.*

### Test 3 — Natural Cross-Box Fusion Events ($N = 13$ Unique Gains vs. Table 1)

| New Prefix → AA | Standard Prefixes | Nearest | Op | Kind | $d_H$ | Tables |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `AG → Gly` | `GG` | `GG` | `('g1', 'id')` | `pos1_only` | 1 | `[13]` |
| `AG → Lys` | `AA` | `AA` | `('id', 'g1')` | `pos2_only` | 1 | `[24, 33]` |
| `AG → Met` | `AU` | `AU` | `('id', 'g2')` | `pos2_only` | 1 | `[34]` |
| `CG → Gln` | `CA` | `CA` | `('id', 'g1')` | `pos2_only` | 1 | `[35]` |
| `CG → Trp` | `UG` | `UG` | `('g1', 'id')` | `pos1_only` | 1 | `[36, 37]` |
| `CU → Ala` | `GC` | `GC` | `('g3', 'g1')` | `mixed` | 2 | `[26]` |
| `CU → Ser` | `AG, UC` | `AG/UC` | `('g2', 'g2')` | `diagonal` | 2 | `[12]` |
| `CU → Thr` | `AC` | `AC` | `('g2', 'g1')` | `mixed` | 2 | `[3]` |
| `UA → Glu` | `GA` | `GA` | `('g2', 'id')` | `pos1_only` | 1 | `[30, 31]` |
| `UA → Leu` | `CU, UU` | `UU` | `('id', 'g3')` | `pos2_only` | 1 | `[16, 22]` |
| `UA → Gln` | `CA` | `CA` | `('g1', 'id')` | `pos1_only` | 1 | `[6, 15, 27, 28]` |
| `UA → Trp` | `UG` | `UG` | `('id', 'g1')` | `pos2_only` | 1 | `[32]` |
| `UG → Gly` | `GG` | `GG` | `('g2', 'id')` | `pos1_only` | 1 | `[25, 37]` |

- **`d_H = 1` (single-base step)**: `10/13 = 0.769` vs. null `6/15 = 0.400` (exact binomial **`p = 0.00779`**).
- **Pure-Klein overall**: `11/13 = 0.846` vs. null `9/15 = 0.600` (exact binomial `p = 0.05790`).
- **Conditional on `d_H = 2` ($N_{d_2} = 3$)** (controlling for trivial single-base proximity): `diagonal = 1/3 (0.333)`, `mixed = 2/3 (0.667)` vs. null `3/9 = 0.333` (exact binomial **`p = 0.70370`**).
- **Pure-Klein axis distribution**: `{'g1': 6, 'g2': 4, 'g3': 1}` (mirrors classical transition bias).
- **Intra-box canonical expansions** (same prefix as Standard Code, excluded from cross-box test): `6`.

### Test 4 — Synthetic Recoded *E. coli* Strains

| Strain | `Leu` | `Arg` | `Ser` |
| :--- | :--- | :--- | :--- |
| **`C321.ΔA`** | `6/6` (`['CU', 'UU']`, `('g1', 'id')`) | `6/6` (`['AG', 'CG']`, `('g2', 'id')`) | `6/6` (`['AG', 'UC']`, `('g3', 'g3')`) |
| **`Syn61Δ3`** | `6/6` (`['CU', 'UU']`, `('g1', 'id')`) | `6/6` (`['AG', 'CG']`, `('g2', 'id')`) | `4/6` (`['AG', 'UC']`, `('g3', 'g3')`) |
| **`Syn57`** | `6/6` (`['CU', 'UU']`, `('g1', 'id')`) | `6/6` (`['AG', 'CG']`, `('g2', 'id')`) | `2/6` (`['AG']`, **bridge broken**) |

---

## Interpretation

1. **Static Standard Code**: No code exceeds three strict 6-fold classes (`0/35`), and against realistic $8\times 8$ codon-box nulls the exact $\{g_1, g_2, g_3\}$ alignment of Leu/Arg/Ser is borderline significant (**$p = 0.0365\text{–}0.0394$**), with Ser's `g3 × g3` bridge also preserving exact S/W pairing-enthalpy parity (shared by only `8/64` box pairs).
2. **Derived Evolutionary Reassignments**: The stronger "distinct non-identity Klein axes" non-crosstalk rule is **not** an inviolable law across derived lineages — Table 13 collides on `g1` (`Gly, Leu`), four natural multi-box fusions use `mixed` operators, and `Syn57` viably eliminates Ser's `g3 × g3` bridge. Across the 13 unique natural cross-box gains, apparent pure-Klein enrichment is largely absorbed by single-base accessibility (**$d_H = 1$, $p = 0.00779$**) and transition bias (`g1:6 > g2:4 > g3:1`), with no residual diagonal enrichment at $d_H = 2$ ($p = 0.70370$).

---

## Caveats & Notes

- **Small sample ($N = 3$)** in the Standard Code limits statistical power; all conclusions reflect a single ancestral code plus correlated mitochondrial/nuclear/bacterial variants.
- **Lineage deduplication**: Test 3 deduplicates by unique `(new_prefix, new_aa)` pair relative to Table 1 rather than reconstructing full phylogenetic transition trees.
- **Minor label fix**: Update `(6/455, *post-hoc)` to `(12/455, *post-hoc)` in `run_null_models()` if you archive a cleaned copy of `test_vchem_6fold.py`.

---

## References

- Hongbo Sun, *No Form Action Theory* (Version 12, December 19, 2026), **Chapter 5.2**, §5.2.3.3 & Theorem V.5.
- NCBI Genetic Codes: `https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt`
- Shulgina, Y., & Eddy, S. R. (2021). A computational screen for alternative genetic codes in over 250,000 genomes. *eLife*, 10:e71402.
- Su, H.-J., et al. (2019). Novel genetic code and record-setting AT-richness in the highly reduced plastid genome of the holoparasitic plant *Balanophora*. *PNAS*, 116(3), 934–943.
- Kivenson, V., et al. (2025). An archaeal genetic code with all TAG codons as pyrrolysine. *Science*, 390(6775).
- Lajoie, M. J., et al. (2013). Genomically recoded organisms expand biological functions. *Science*, 342(6156), 357–360.
- Fredens, J., et al. (2019). Total synthesis of *Escherichia coli* with a recoded genome. *Nature*, 569, 514–518.
- Robertson, W. E., et al. (2021). Sense codon reassignment enables viral resistance and encoded polymer synthesis. *Science*, 372(6546), 1057–1062.
- Robertson, W. E., et al. (2025). *Escherichia coli* with a 57-codon genetic code. *Science*, 389(6764).

## License

- Apache-2.0