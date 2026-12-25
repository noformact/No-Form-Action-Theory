"""
test_vchem_6fold.py
Quantitative test of NFAT Chapter 5.2 (Theorem V.5):
Does the alignment between V_chem = {id, g1, g2, g3} and 6-fold degenerate
amino acids (Leu, Arg, Ser) reflect a strong structural constraint or a
small-sample coincidence?

Data sources:
  1. Live NCBI Genetic Codes file: https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt
     (with verified INSDC/NCBI offline snapshot fallback via --offline or network failure)
  2. Shulgina & Eddy (2021, eLife 10:e71402) bacterial codes (numbered 34-37)
  3. Balanophoraceae plastid code (Table 32, Su et al. 2019 PNAS)
  4. Kivenson et al. (2025, Science 390:6775) unconditional TAG->Pyl archaeal code
  5. Synthetic recoded E. coli strains: C321.ΔA (63), Syn61Δ3 (61), Syn57 (57)

Zero external dependencies (Python 3.9+ stdlib only).
Usage:
    python test_vchem_6fold.py              # fetch live NCBI gc.prt + extras
    python test_vchem_6fold.py --offline    # run on embedded verified snapshot
    python test_vchem_6fold.py --file gc.prt --trials 500000
"""

from __future__ import annotations

import argparse
import math
import random
import re
import urllib.request
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from typing import Mapping


NCBI_GC_PRT_URL = "https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt"

BASE1 = "UUUUUUUUUUUUUUUUCCCCCCCCCCCCCCCCAAAAAAAAAAAAAAAAGGGGGGGGGGGGGGGG"
BASE2 = "UUUUCCCCAAAAGGGG" * 4
BASE3 = "UCAG" * 16
CODONS: tuple[str, ...] = tuple(b1 + b2 + b3 for b1, b2, b3 in zip(BASE1, BASE2, BASE3))
CODON_TO_IDX: dict[str, int] = {c: i for i, c in enumerate(CODONS)}

# Standard Genetic Code (INSDC / NCBI transl_table=1, verified 64-char ncbieaa)
STD_AA = "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"

# V_chem acting on RNA alphabet {U, C, A, G} (Chapter 5.2, §5.2.3.3)
V_CHEM: dict[str, dict[str, str]] = {
    "id": {"U": "U", "C": "C", "A": "A", "G": "G"},
    "g1": {"A": "G", "G": "A", "C": "U", "U": "C"},  # R/Y ring geometry (transition)
    "g2": {"A": "C", "C": "A", "G": "U", "U": "G"},  # M/K major-groove polarity
    "g3": {"A": "U", "U": "A", "G": "C", "C": "G"},  # S/W pairing enthalpy
}

AA_3LETTER: dict[str, str] = {
    "A": "Ala", "C": "Cys", "D": "Asp", "E": "Glu", "F": "Phe",
    "G": "Gly", "H": "His", "I": "Ile", "K": "Lys", "L": "Leu",
    "M": "Met", "N": "Asn", "O": "Pyl", "P": "Pro", "Q": "Gln",
    "R": "Arg", "S": "Ser", "T": "Thr", "V": "Val", "W": "Trp",
    "Y": "Tyr",
}

NON_SENSE_SYMBOLS = frozenset({"*", "-"})


@dataclass(frozen=True)
class CodeTable:
    code_id: int | str
    name: str
    category: str  # "natural_ncbi" | "natural_literature" | "synthetic"
    aa: str        # length-64 string in CODONS order ('*'=stop, '-'=deleted/blank)


def patch_code(overrides: Mapping[str, str], base: str = STD_AA) -> str:
    chars = list(base)
    for codon, aa in overrides.items():
        chars[CODON_TO_IDX[codon.replace("T", "U")]] = aa
    return "".join(chars)


def _table_sort_key(cid: int | str) -> tuple[int, int | str]:
    return (0, cid) if isinstance(cid, int) else (1, cid)


# =============================================================================
# 1. Embedded Verified Snapshot (INSDC / NCBI Tables 1-33 + Literature + Syn)
# =============================================================================

EMBEDDED_NCBI_TABLES: list[CodeTable] = [
    CodeTable(1, "Standard Code", "natural_ncbi", patch_code({})),
    CodeTable(2, "Vertebrate Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AUA": "M", "AGA": "*", "AGG": "*"})),
    CodeTable(3, "Yeast Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AUA": "M", "CUU": "T", "CUC": "T", "CUA": "T", "CUG": "T"})),
    CodeTable(4, "Mold/Protozoan/Coelenterate Mito & Mycoplasma", "natural_ncbi",
              patch_code({"UGA": "W"})),
    CodeTable(5, "Invertebrate Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AUA": "M", "AGA": "S", "AGG": "S"})),
    CodeTable(6, "Ciliate/Dasycladacean/Hexamita Nuclear", "natural_ncbi",
              patch_code({"UAA": "Q", "UAG": "Q"})),
    CodeTable(9, "Echinoderm & Flatworm Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AAA": "N", "AGA": "S", "AGG": "S"})),
    CodeTable(10, "Euplotid Nuclear", "natural_ncbi",
              patch_code({"UGA": "C"})),
    CodeTable(11, "Bacterial, Archaeal & Plant Plastid", "natural_ncbi",
              patch_code({})),
    CodeTable(12, "Alternative Yeast Nuclear (CUG-Ser)", "natural_ncbi",
              patch_code({"CUG": "S"})),
    CodeTable(13, "Ascidian Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AUA": "M", "AGA": "G", "AGG": "G"})),
    CodeTable(14, "Alternative Flatworm Mitochondrial", "natural_ncbi",
              patch_code({"UAA": "Y", "UGA": "W", "AAA": "N", "AGA": "S", "AGG": "S"})),
    CodeTable(15, "Blepharisma Nuclear", "natural_ncbi",
              patch_code({"UAG": "Q"})),
    CodeTable(16, "Chlorophycean Mitochondrial", "natural_ncbi",
              patch_code({"UAG": "L"})),
    CodeTable(21, "Trematode Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AUA": "M", "AAA": "N", "AGA": "S", "AGG": "S"})),
    CodeTable(22, "Scenedesmus obliquus Mitochondrial", "natural_ncbi",
              patch_code({"UCA": "*", "UAG": "L"})),
    CodeTable(23, "Thraustochytrium Mitochondrial", "natural_ncbi",
              patch_code({"UUA": "*"})),
    CodeTable(24, "Pterobranchia (Rhabdopleuridae) Mitochondrial", "natural_ncbi",
              patch_code({"UGA": "W", "AGA": "S", "AGG": "K"})),
    CodeTable(25, "Candidate Division SR1 & Gracilibacteria", "natural_ncbi",
              patch_code({"UGA": "G"})),
    CodeTable(26, "Pachysolen tannophilus Nuclear (CUG-Ala)", "natural_ncbi",
              patch_code({"CUG": "A"})),
    CodeTable(27, "Karyorelict Nuclear (cond. UGA=*/W)", "natural_ncbi",
              patch_code({"UAA": "Q", "UAG": "Q", "UGA": "W"})),
    CodeTable(28, "Condylostoma Nuclear (cond. all 3 stops)", "natural_ncbi",
              patch_code({"UAA": "Q", "UAG": "Q", "UGA": "W"})),
    CodeTable(29, "Mesodinium Nuclear", "natural_ncbi",
              patch_code({"UAA": "Y", "UAG": "Y"})),
    CodeTable(30, "Peritrich Nuclear", "natural_ncbi",
              patch_code({"UAA": "E", "UAG": "E"})),
    CodeTable(31, "Blastocrithidia Nuclear (cond. UAA/UAG=*/E)", "natural_ncbi",
              patch_code({"UAA": "E", "UAG": "E", "UGA": "W"})),
    CodeTable(33, "Cephalodiscidae Mitochondrial UAA-Tyr", "natural_ncbi",
              patch_code({"UAA": "Y", "UGA": "W", "AGA": "S", "AGG": "K"})),
]

EXTRA_NATURAL_TABLES: list[CodeTable] = [
    CodeTable(32, "Balanophoraceae Plastid (Su et al. 2019)", "natural_literature",
              patch_code({"UAG": "W"})),
    CodeTable(34, "Enterosoma (Shulgina & Eddy 2021)", "natural_literature",
              patch_code({"AGG": "M"})),
    CodeTable(35, "Peptacetobacter (Shulgina & Eddy 2021)", "natural_literature",
              patch_code({"CGG": "Q"})),
    CodeTable(36, "Anaerococcus/Onthovivens (Shulgina & Eddy 2021)", "natural_literature",
              patch_code({"CGG": "W"})),
    CodeTable(37, "Absconditabacterales (Shulgina & Eddy 2021)", "natural_literature",
              patch_code({"UGA": "G", "CGA": "W", "CGG": "W"})),
    CodeTable("Pyl", "Archaeal Unconditional TAG->Pyl (Kivenson et al. 2025)", "natural_literature",
              patch_code({"UAG": "O"})),
]

SYNTHETIC_TABLES: list[CodeTable] = [
    CodeTable("C321.dA", "Synthetic E. coli C321.ΔA (63 codons)", "synthetic",
              patch_code({"UAG": "-"})),
    CodeTable("Syn61d3", "Synthetic E. coli Syn61Δ3 (61 codons)", "synthetic",
              patch_code({"UCG": "-", "UCA": "-", "UAG": "-"})),
    CodeTable("Syn57", "Synthetic E. coli Syn57 (57 codons, Science 2025)", "synthetic",
              patch_code({"UCG": "-", "UCA": "-", "UCC": "-", "UCU": "-",
                          "GCG": "-", "GCA": "-", "UAG": "-"})),
]


def parse_ncbi_gc_prt(text: str) -> list[CodeTable]:
    """Parse ASN.1 formatted NCBI gc.prt into CodeTable records."""
    cleaned = "\n".join(line.split("--", 1)[0] for line in text.splitlines())
    blocks = re.findall(r"\{([^{}]+)\}", cleaned)
    tables: list[CodeTable] = []
    for block in blocks:
        id_m = re.search(r"\bid\s+(\d+)\b", block)
        name_m = re.search(r'\bname\s+"([^"]+)"', block)
        aa_m = re.search(r'\bncbieaa\s+"([A-Z*\-]{64})"', block)
        if id_m and name_m and aa_m:
            tables.append(CodeTable(int(id_m.group(1)), name_m.group(1), "natural_ncbi", aa_m.group(1)))
    return tables


def load_all_tables(offline: bool = False, file_path: str | None = None) -> tuple[list[CodeTable], str]:
    by_id: dict[int | str, CodeTable] = {}
    source_note: str

    if file_path is not None:
        with open(file_path, "r", encoding="utf-8", errors="replace") as fh:
            parsed = parse_ncbi_gc_prt(fh.read())
        if not parsed:
            raise RuntimeError(f"No valid genetic code tables parsed from {file_path}")
        for t in parsed:
            by_id[t.code_id] = t
        source_note = f"local file {file_path} ({len(parsed)} NCBI tables)"
    elif offline:
        for t in EMBEDDED_NCBI_TABLES:
            by_id[t.code_id] = t
        source_note = f"embedded INSDC/NCBI snapshot ({len(EMBEDDED_NCBI_TABLES)} tables)"
    else:
        try:
            req = urllib.request.Request(NCBI_GC_PRT_URL, headers={"User-Agent": "NFAT-Vchem-Test/1.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                parsed = parse_ncbi_gc_prt(resp.read().decode("utf-8", errors="replace"))
            if not parsed:
                raise RuntimeError("Empty parse result")
            for t in parsed:
                by_id[t.code_id] = t
            source_note = f"live NCBI gc.prt ({len(parsed)} tables)"
        except Exception as exc:
            for t in EMBEDDED_NCBI_TABLES:
                by_id[t.code_id] = t
            source_note = f"embedded snapshot (live fetch failed: {exc})"

    # Do not overwrite if a live gc.prt update has already adopted the numeric ID
    for t in EXTRA_NATURAL_TABLES + SYNTHETIC_TABLES:
        if t.code_id not in by_id:
            by_id[t.code_id] = t

    return [by_id[k] for k in sorted(by_id, key=_table_sort_key)], source_note


# =============================================================================
# 2. V_chem Algebra & Prefix-Operator Classification
# =============================================================================

def verify_vchem_group() -> None:
    """Verify V_chem = {id, g1, g2, g3} forms a Klein four-group."""
    for name, p in V_CHEM.items():
        for b in "UCAG":
            assert p[p[b]] == b, f"{name} is not an involution on {b}"
    for b in "UCAG":
        assert V_CHEM["g1"][V_CHEM["g2"][b]] == V_CHEM["g3"][b]
        assert V_CHEM["g2"][V_CHEM["g3"][b]] == V_CHEM["g1"][b]
        assert V_CHEM["g3"][V_CHEM["g1"][b]] == V_CHEM["g2"][b]


def base_op(b1: str, b2: str) -> str:
    for name, perm in V_CHEM.items():
        if perm[b1] == b2:
            return name
    raise ValueError(f"Unknown RNA base pair: ({b1}, {b2})")


def prefix_op(p1: str, p2: str) -> tuple[str, str]:
    return base_op(p1[0], p2[0]), base_op(p1[1], p2[1])


def classify_op(op: tuple[str, str]) -> tuple[str, str | None, int]:
    """Return (kind, pure_klein_axis_or_None, hamming_distance)."""
    h1, h2 = op
    if h1 == "id" and h2 == "id":
        return "identity", None, 0
    if h1 != "id" and h2 == "id":
        return "pos1_only", h1, 1
    if h1 == "id" and h2 != "id":
        return "pos2_only", h2, 1
    if h1 == h2:
        return "diagonal", h1, 2
    return "mixed", None, 2


def sw_signature(prefix: str) -> tuple[str, str]:
    return tuple("S" if b in "GC" else "W" for b in prefix)  # type: ignore[return-value]


def exact_binom_ge(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i)) for i in range(k, n + 1))


# =============================================================================
# 3. Code Table Analysis & Theorem V.5 Audit
# =============================================================================

def codons_by_aa(table: CodeTable) -> dict[str, list[str]]:
    grouped: dict[str, list[str]] = defaultdict(list)
    for codon, aa in zip(CODONS, table.aa):
        if aa not in NON_SENSE_SYMBOLS:
            grouped[aa].append(codon)
    return dict(grouped)


def std_diffs(table: CodeTable) -> list[str]:
    return [
        f"{c}:{s}->{a}"
        for c, s, a in zip(CODONS, STD_AA, table.aa)
        if s != a
    ]


def analyze_table(table: CodeTable) -> dict[str, object]:
    groups = codons_by_aa(table)
    six_folds: list[dict[str, object]] = []
    ge_six: list[tuple[str, int]] = []
    multi_box: list[dict[str, object]] = []

    for aa, cs in sorted(groups.items()):
        deg = len(cs)
        if deg >= 6:
            ge_six.append((aa, deg))
        prefixes = sorted({c[:2] for c in cs})
        if len(prefixes) >= 2:
            pair_info = []
            for p1, p2 in combinations(prefixes, 2):
                op = prefix_op(p1, p2)
                kind, axis, dh = classify_op(op)
                pair_info.append((p1, p2, op, kind, axis, dh))
            rec = {"aa": aa, "deg": deg, "prefixes": prefixes, "pairs": pair_info}
            multi_box.append(rec)
            if deg == 6:
                six_folds.append(rec)

    axes_6fold: list[tuple[str, str | None]] = []
    all_pure_6 = True
    for rec in six_folds:
        pairs = rec["pairs"]
        assert isinstance(pairs, list)
        if len(pairs) == 1:
            _, _, _, _, axis, _ = pairs[0]
            axes_6fold.append((str(rec["aa"]), axis))
            if axis is None:
                all_pure_6 = False
        else:
            axes_6fold.append((str(rec["aa"]), None))
            all_pure_6 = False

    non_null_axes = [ax for _, ax in axes_6fold if ax is not None]
    distinct_axes_6 = (len(non_null_axes) == len(set(non_null_axes))) and all_pure_6

    deg_hist = Counter(len(cs) for cs in groups.values())
    n_stop = table.aa.count("*")
    n_blank = table.aa.count("-")
    return {
        "n_aa": len(groups),
        "n_sense": 64 - n_stop - n_blank,
        "n_stop": n_stop,
        "n_blank": n_blank,
        "deg_hist": dict(sorted(deg_hist.items())),
        "n_6fold": len(six_folds),
        "ge_six": ge_six,
        "six_folds": six_folds,
        "multi_box": multi_box,
        "axes_6fold": axes_6fold,
        "all_pure_6": all_pure_6,
        "distinct_axes_6": distinct_axes_6,
    }


def print_table_audit(tables: list[CodeTable]) -> None:
    print("=" * 84)
    print("TEST 1: COMPLETE VARIANT GENETIC CODE AUDIT (THEOREM V.5 CHECK)")
    print("=" * 84)
    print(f"{'ID':<9} {'Sense':>5} {'Stop':>4} {'#AA':>3} {'#6f':>3} {'≥6-fold':<14} {'6f Axes':<24} {'Pure/Dist'}")
    print("-" * 84)

    cap_violations = []
    mixed_multibox_events = []
    axis_collisions = []

    for t in tables:
        info = analyze_table(t)
        ge6_str = ",".join(f"{AA_3LETTER.get(a, a)}({d})" for a, d in info["ge_six"]) or "-"
        axes_str = ",".join(f"{AA_3LETTER.get(a, a)}:{ax or 'MIX'}" for a, ax in info["axes_6fold"]) or "-"
        status = f"{'Y' if info['all_pure_6'] else 'N'}/{'Y' if info['distinct_axes_6'] else 'N'}"
        print(f"{str(t.code_id):<9} {info['n_sense']:>5} {info['n_stop']:>4} {info['n_aa']:>3} "
              f"{info['n_6fold']:>3} {ge6_str:<14} {axes_str:<24} {status}")

        if info["n_6fold"] > 3:  # type: ignore[operator]
            cap_violations.append((t.code_id, t.name, info["n_6fold"]))
        if not info["distinct_axes_6"] and info["n_6fold"] >= 2:  # type: ignore[operator]
            axis_collisions.append((t.code_id, t.name, info["axes_6fold"]))

        for rec in info["multi_box"]:  # type: ignore[union-attr]
            aa = rec["aa"]
            deg = rec["deg"]
            for p1, p2, op, kind, axis, dh in rec["pairs"]:
                if kind == "mixed":
                    mixed_multibox_events.append((t.code_id, AA_3LETTER.get(aa, aa), deg, p1, p2, op))

    print("-" * 84)
    print(f"Total codes audited: {len(tables)}")
    print(f"Codes with STRICT #6-fold > 3: {len(cap_violations)} -> {cap_violations}")
    print(f"Codes with 6-fold Klein-axis collision or non-pure 6-fold: {len(axis_collisions)}")
    for cid, name, axes in axis_collisions:
        print(f"  - Table {cid} ({name}): {axes}")
    print(f"Multi-box pairs using MIXED (g_j, g_k) operators (j != k): {len(mixed_multibox_events)}")
    for cid, aa3, deg, p1, p2, op in mixed_multibox_events:
        print(f"  - Table {cid}: {aa3}({deg}) {p1}<->{p2} uses {op}")
    print()


# =============================================================================
# 4. Combinatorial & Monte Carlo Null Models for Standard Code (Leu/Arg/Ser)
# =============================================================================

def run_null_models(n_trials: int, seed: int = 42) -> None:
    print("=" * 84)
    print("TEST 2: NULL-MODEL SIGNIFICANCE OF STANDARD CODE (Leu, Arg, Ser) ALIGNMENT")
    print("=" * 84)

    # (A) Abstract 15 non-identity operators in (V_chem × V_chem) \ {(id, id)}
    all_ops = [(h1, h2) for h1 in V_CHEM for h2 in V_CHEM if not (h1 == "id" and h2 == "id")]
    assert len(all_ops) == 15
    pure_ops = [op for op in all_ops if classify_op(op)[1] is not None]
    d1_ops = [op for op in all_ops if classify_op(op)[2] == 1]
    diag_ops = [op for op in all_ops if classify_op(op)[0] == "diagonal"]
    assert len(pure_ops) == 9 and len(d1_ops) == 6 and len(diag_ops) == 3

    def _stats_for_triples(triples: list[tuple[tuple[str, str], ...]]) -> dict[str, float]:
        tot = len(triples)
        pure = 0
        pure_distinct = 0
        two_d1_one_diag_dist = 0
        all_d1 = 0
        for tri in triples:
            cl = [classify_op(op) for op in tri]
            axes = [c[1] for c in cl]
            dhs = [c[2] for c in cl]
            kinds = [c[0] for c in cl]
            if all(ax is not None for ax in axes):
                pure += 1
                if len(set(axes)) == 3:
                    pure_distinct += 1
                    if sorted(dhs) == [1, 1, 2] and kinds.count("diagonal") == 1:
                        two_d1_one_diag_dist += 1
            if all(d == 1 for d in dhs):
                all_d1 += 1
        return {
            "pure": pure / tot,
            "pure_distinct": pure_distinct / tot,
            "two_d1_one_diag_dist": two_d1_one_diag_dist / tot,
            "all_d1": all_d1 / tot,
        }

    abs_triples = list(combinations(all_ops, 3))
    s_abs = _stats_for_triples(abs_triples)
    print(f"[Null A] Abstract 15 non-identity ops (exact, C(15,3)={len(abs_triples)}):")
    print(f"  P(all 3 pure-Klein)                              = {s_abs['pure']:.4f}  (84/455)")
    print(f"  P(all 3 pure-Klein AND distinct {{g1,g2,g3}})     = {s_abs['pure_distinct']:.4f}  (27/455)")
    print(f"  P(2×dH=1 + 1×diagonal, distinct {{g1,g2,g3}})*    = {s_abs['two_d1_one_diag_dist']:.4f}  (12/455, *post-hoc)")
    print("  Conditional on dH=(1,1,2): P(distinct {g1,g2,g3}) = 0.0889  (12/15 × 1/9 = 4/45)\n")

    # (B) Standard Code 8 four-fold boxes × 8 split boxes (exact enumeration of 64 pairs)
    box_aas: dict[str, set[str]] = defaultdict(set)
    box_aa_counts: dict[str, Counter[str]] = defaultdict(Counter)
    for c, a in zip(CODONS, STD_AA):
        box_aas[c[:2]].add(a)
        if a != "*":
            box_aa_counts[c[:2]][a] += 1

    four_boxes = sorted(p for p, s in box_aas.items() if len(s) == 1)
    split_boxes = sorted(p for p, s in box_aas.items() if len(s) > 1)
    assert len(four_boxes) == 8 and len(split_boxes) == 8

    # Exact 64-pair landscape
    kind_counts = Counter()
    dh_counts = Counter()
    sw_count = 0
    for f in four_boxes:
        for s in split_boxes:
            kind, _, dh = classify_op(prefix_op(f, s))
            kind_counts[kind] += 1
            dh_counts[dh] += 1
            if sw_signature(f) == sw_signature(s):
                sw_count += 1
    print("[Landscape] All 64 (4-box × split-box) pairs in Standard Code:")
    print(f"  4-boxes:     {four_boxes}")
    print(f"  split-boxes: {split_boxes}")
    print(f"  By kind: {dict(kind_counts)}  (pure-Klein = {64 - kind_counts['mixed']}/64 = {(64 - kind_counts['mixed'])/64:.3f})")
    print(f"  By d_H:  dH=1 -> {dh_counts[1]}/64, dH=2 -> {dh_counts[2]}/64")
    print(f"  S/W signature preserved at both pos1 & pos2: {sw_count}/64\n")

    # Real 12 sense doublets (2-codon blocks inside split boxes, excl. Stop)
    doublets: list[tuple[str, str]] = [
        (p, a) for p in split_boxes for a, cnt in box_aa_counts[p].items() if cnt == 2
    ]
    assert len(doublets) == 12

    rng = random.Random(seed)

    def _mc_run(mode: str) -> dict[str, float]:
        pure = 0
        pure_dist = 0
        two_d1_diag_dist = 0
        sw_ge1 = 0
        for _ in range(n_trials):
            fs = rng.sample(four_boxes, 3)
            if mode == "allow_shared_split":
                ss = [rng.choice(split_boxes) for _ in range(3)]
            elif mode == "distinct_splits":
                ss = rng.sample(split_boxes, 3)
            elif mode == "distinct_doublets":
                ss = [p for p, _ in rng.sample(doublets, 3)]
            else:
                raise ValueError(mode)
            ops = [prefix_op(f, s) for f, s in zip(fs, ss)]
            cl = [classify_op(op) for op in ops]
            axes = [c[1] for c in cl]
            dhs = [c[2] for c in cl]
            kinds = [c[0] for c in cl]
            if all(ax is not None for ax in axes):
                pure += 1
                if len(set(axes)) == 3:
                    pure_dist += 1
                    if sorted(dhs) == [1, 1, 2] and kinds.count("diagonal") == 1:
                        two_d1_diag_dist += 1
            if any(sw_signature(f) == sw_signature(s) for f, s in zip(fs, ss)):
                sw_ge1 += 1
        return {
            "pure": pure / n_trials,
            "pure_dist": pure_dist / n_trials,
            "two_d1_diag_dist": two_d1_diag_dist / n_trials,
            "sw_ge1": sw_ge1 / n_trials,
        }

    for label, mode in [
        ("[Null B1] 3 distinct 4-boxes × 3 split-boxes (shared split allowed, like Arg/Ser)", "allow_shared_split"),
        ("[Null B2] 3 distinct 4-boxes × 3 distinct split-boxes", "distinct_splits"),
        ("[Null B3] 3 distinct 4-boxes × 3 distinct sense doublets (12 total, Theorem V.5 wording)", "distinct_doublets"),
    ]:
        res = _mc_run(mode)
        print(f"{label}  (MC n={n_trials:,}):")
        print(f"  P(all 3 pure-Klein)                           = {res['pure']:.4f}")
        print(f"  P(all 3 pure-Klein AND distinct {{g1,g2,g3}})  = {res['pure_dist']:.4f}")
        print(f"  P(2×dH=1 + 1×diagonal, distinct {{g1,g2,g3}})* = {res['two_d1_diag_dist']:.4f}  (*post-hoc)")
        print(f"  P(at least 1 exact S/W-preserving pair)       = {res['sw_ge1']:.4f}")
    print()


# =============================================================================
# 5. Evolutionary Cross-Box Reassignment Audit (Natural Variant Codes)
# =============================================================================

def run_evolutionary_reassignment_test(tables: list[CodeTable]) -> None:
    print("=" * 84)
    print("TEST 3: NATURAL CROSS-BOX FUSION EVENTS (CONTROLLING FOR d_H=1 MUTATION BIAS)")
    print("=" * 84)

    std_prefixes: dict[str, set[str]] = defaultdict(set)
    for c, a in zip(CODONS, STD_AA):
        if a != "*":
            std_prefixes[a].add(c[:2])

    # Deduplicate to unique (new_prefix, new_aa) cross-box amino-acid-gain events
    fusions: dict[tuple[str, str], list[int | str]] = defaultdict(list)
    intra_expansions: dict[tuple[str, str], list[int | str]] = defaultdict(list)

    for t in tables:
        if t.category == "synthetic" or t.code_id in (1, 11):
            continue
        for c, s_aa, n_aa in zip(CODONS, STD_AA, t.aa):
            if n_aa == s_aa or n_aa in NON_SENSE_SYMBOLS:
                continue
            pref = c[:2]
            if pref in std_prefixes.get(n_aa, set()):
                intra_expansions[(pref, n_aa)].append(t.code_id)
            elif n_aa in std_prefixes:  # canonical aa gaining a NEW prefix box
                fusions[(pref, n_aa)].append(t.code_id)

    print(f"Unique cross-box canonical aa-gain fusions across natural tables: {len(fusions)}")
    print(f"  {'NewPfx->AA':<12} {'StdPfxs':<10} {'Nearest':<8} {'Op':<12} {'Kind':<10} {'dH':>2}  Tables")
    print("  " + "-" * 78)

    n_d1 = 0
    n_pk = 0
    n_d2_diag = 0
    n_d2_mixed = 0
    axis_hist: Counter[str] = Counter()

    for (pref, aa), tids in sorted(fusions.items()):
        targets = sorted(std_prefixes[aa])
        # Choose nearest existing prefix by Hamming distance (deterministic tie-break)
        scored = sorted((classify_op(prefix_op(pref, tp))[2], tp) for tp in targets)
        min_dh, nearest = scored[0]
        tied = [tp for dh, tp in scored if dh == min_dh]
        op = prefix_op(pref, nearest)
        kind, axis, dh = classify_op(op)

        if dh == 1:
            n_d1 += 1
        elif kind == "diagonal":
            n_d2_diag += 1
        elif kind == "mixed":
            n_d2_mixed += 1
        if axis is not None:
            n_pk += 1
            axis_hist[axis] += 1

        tied_note = f"{'/'.join(tied)}"
        uniq_tids = ",".join(str(x) for x in dict.fromkeys(tids))
        print(f"  {pref}->{AA_3LETTER[aa]:<4}    {','.join(targets):<10} {tied_note:<8} {str(op):<12} "
              f"{kind:<10} {dh:>2}  [{uniq_tids}]")

    n_tot = len(fusions)
    n_d2 = n_d2_diag + n_d2_mixed
    print("  " + "-" * 78)
    print(f"Summary over N = {n_tot} unique natural cross-box fusions (nearest existing prefix):")
    print(f"  d_H = 1 (single-base step): {n_d1}/{n_tot} = {n_d1/n_tot:.3f} "
          f"(null 6/15=0.400, exact binom p = {exact_binom_ge(n_d1, n_tot, 6/15):.5f})")
    print(f"  Pure-Klein (dH=1 or diag):  {n_pk}/{n_tot} = {n_pk/n_tot:.3f} "
          f"(null 9/15=0.600, exact binom p = {exact_binom_ge(n_pk, n_tot, 9/15):.5f})")
    if n_d2 > 0:
        print(f"  >>> CONDITIONAL ON d_H = 2 (removes trivial single-base bias): N_d2 = {n_d2}")
        print(f"      diagonal (g_k, g_k) = {n_d2_diag}/{n_d2} = {n_d2_diag/n_d2:.3f}, "
              f"mixed (g_j, g_k) = {n_d2_mixed}/{n_d2} = {n_d2_mixed/n_d2:.3f}")
        print(f"      (null diagonal frac = 3/9 = 0.333, exact binom p = {exact_binom_ge(n_d2_diag, n_d2, 3/9):.5f})")
    print(f"  Klein axis distribution (nearest, pure only): {dict(sorted(axis_hist.items()))}")
    print(f"  Intra-box canonical expansions (same prefix as std, e.g. AGA->S): {len(intra_expansions)}")
    print()


# =============================================================================
# 6. Synthetic Recoding Impact on Ser/Leu/Arg Bridges
# =============================================================================

def print_synthetic_bridge_summary(tables: list[CodeTable]) -> None:
    print("=" * 84)
    print("TEST 4: SYNTHETIC RECODED E. COLI STRAINS (STATUS OF THE 3 STANDARD 6-FOLD BRIDGES)")
    print("=" * 84)
    std_groups = codons_by_aa(CodeTable(1, "Std", "natural_ncbi", STD_AA))
    for t in tables:
        if t.category != "synthetic":
            continue
        grp = codons_by_aa(t)
        print(f"Strain: {t.name}  (diffs vs Std: {', '.join(std_diffs(t))})")
        for aa in ("L", "R", "S"):
            cs = grp.get(aa, [])
            pfxs = sorted({c[:2] for c in cs})
            bridge = prefix_op(pfxs[0], pfxs[1]) if len(pfxs) == 2 else "BROKEN (single prefix)"
            print(f"  {AA_3LETTER[aa]}: {len(cs)}/{len(std_groups[aa])} codons, prefixes={pfxs}, bridge={bridge}")
    print()


def main() -> None:
    parser = argparse.ArgumentParser(description="Test NFAT Ch. 5.2 V_chem vs. 6-fold amino acids.")
    parser.add_argument("--offline", action="store_true", help="Use embedded verified snapshot only.")
    parser.add_argument("--file", type=str, default=None, help="Path to local NCBI gc.prt file.")
    parser.add_argument("--trials", type=int, default=200_000, help="Monte Carlo trial count (default: 200000).")
    args = parser.parse_args()

    verify_vchem_group()
    tables, source_note = load_all_tables(offline=args.offline, file_path=args.file)
    print(f"Data source: {source_note} + extras -> {len(tables)} total genetic code tables.\n")

    print_table_audit(tables)
    run_null_models(n_trials=args.trials)
    run_evolutionary_reassignment_test(tables)
    print_synthetic_bridge_summary(tables)


if __name__ == "__main__":
    main()