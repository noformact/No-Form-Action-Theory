"""
isolation_logic.py
No Form Action Theory (NFAT) -- Chapter 3.12 "Isolation Logic" Python Prototype

Pure standard library, zero external dependencies. Run directly with:
    python isolation_logic.py
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from itertools import product
from typing import Callable, Iterable, Mapping


# =============================================================================
# 1. Two-Stratum Four-Valued Universe: V = V_dial ∪ L,  B_2 = V_dial ∩ L = {F, T}
# =============================================================================

class Val(Enum):
    """Total valuation universe of Isolation Logic: V = {F, T, T | F, Ind}."""

    F = "F"
    T = "T"
    TF = "T | F"
    IND = "Ind"

    def __str__(self) -> str:
        return self.value


ALL_V: tuple[Val, ...] = (Val.F, Val.T, Val.TF, Val.IND)
V_DIAL: tuple[Val, ...] = (Val.F, Val.T, Val.IND)      # Dialectical stratum
LATTICE: tuple[Val, ...] = (Val.F, Val.TF, Val.T)      # Formal lattice stratum (F ≤ T|F ≤ T)
B2: frozenset[Val] = frozenset({Val.F, Val.T})         # Classical Boolean core B_2
OPPOSITION_DYAD: frozenset[Val] = frozenset({Val.F, Val.T})  # Unordered opposing dyad {T, F}

DES_STRICT: frozenset[Val] = frozenset({Val.T})              # K_3 designated set Des_+
DES_TOLERANT: frozenset[Val] = frozenset({Val.T, Val.TF})    # LP designated set Des_±

_L_ORDER: dict[Val, int] = {Val.F: 0, Val.TF: 1, Val.T: 2}
_L_FROM_ORDER: dict[int, Val] = {0: Val.F, 1: Val.TF, 2: Val.T}
_NOT_L: dict[Val, Val] = {Val.F: Val.T, Val.T: Val.F, Val.TF: Val.TF}


# =============================================================================
# 2. Cross-Layer Maps & Core Algebraic Operators (strictly typed per §3.12.1.2)
# =============================================================================

def pi(x: Val) -> Val:
    """Cross-layer projection π: V → L (also written not(Ind) = T | F); fixes L pointwise."""
    return Val.TF if x is Val.IND else x


def sigma(x: Val) -> Val:
    """Cross-layer ascent σ: V → V_dial (maps T | F back to Ind); fixes V_dial pointwise."""
    return Val.IND if x is Val.TF else x


def oppose(x: Val) -> frozenset[Val]:
    """Inverse dialectical decomposition oppose: {Ind} → {{T, F}} (unordered dyad, no 5th value)."""
    if x is not Val.IND:
        raise TypeError(f"Domain of oppose is {{Ind}} only; received: {x}")
    return OPPOSITION_DYAD


def l_leq(a: Val, b: Val) -> bool:
    """Linear truth-order on the formal lattice stratum: F ≤ T | F ≤ T (pulled back along π)."""
    return _L_ORDER[pi(a)] <= _L_ORDER[pi(b)]


def info_leq(a: Val, b: Val) -> bool:
    """Approximation (information) order ⪯_info: T | F ⪯_info F and T | F ⪯_info T (F, T incomparable)."""
    pa, pb = pi(a), pi(b)
    return pa is pb or pa is Val.TF


def not_f(x: Val) -> Val:
    """Formal negation not_F (pulled back to V via π, so ¬_F Ind = T | F)."""
    return _NOT_L[pi(x)]


def meet(a: Val, b: Val) -> Val:
    """Formal conjunction ∧ (min_≤ on L, pulled back to V via π)."""
    return _L_FROM_ORDER[min(_L_ORDER[pi(a)], _L_ORDER[pi(b)])]


def join(a: Val, b: Val) -> Val:
    """Formal disjunction ∨ (max_≤ on L, pulled back to V via π)."""
    return _L_FROM_ORDER[max(_L_ORDER[pi(a)], _L_ORDER[pi(b)])]


def imp_k(a: Val, b: Val) -> Val:
    """Kleene material implication a →_K b := not_F(a) ∨ b (pulled back to V via π)."""
    return join(not_f(a), b)


def unify(a: Val, b: Val) -> Val:
    """Dialectical unification operator (commutative idempotent join-semilattice on V_dial; extended via σ)."""
    sa, sb = sigma(a), sigma(b)
    return sa if sa is sb else Val.IND


# =============================================================================
# 3. Set-Lifting Semantics ι (Minkowski elementwise lifting; verified equal on L)
# =============================================================================

def iota(x: Val) -> frozenset[Val]:
    p = pi(x)
    if p is Val.F:
        return frozenset({Val.F})
    if p is Val.T:
        return frozenset({Val.T})
    return frozenset({Val.F, Val.T})


def from_iota(subset: frozenset[Val]) -> Val:
    if subset == frozenset({Val.F}):
        return Val.F
    if subset == frozenset({Val.T}):
        return Val.T
    if subset == frozenset({Val.F, Val.T}):
        return Val.TF
    raise ValueError(f"Invalid non-empty subset of B_2: {subset}")


def _b2_bool(v: Val) -> bool:
    return v is Val.T


def _bool_b2(b: bool) -> Val:
    return Val.T if b else Val.F


def minkowski_not(x: Val) -> Val:
    return from_iota(frozenset(_bool_b2(not _b2_bool(u)) for u in iota(x)))


def minkowski_meet(a: Val, b: Val) -> Val:
    return from_iota(
        frozenset(_bool_b2(_b2_bool(u) and _b2_bool(v)) for u in iota(a) for v in iota(b))
    )


def minkowski_join(a: Val, b: Val) -> Val:
    return from_iota(
        frozenset(_bool_b2(_b2_bool(u) or _b2_bool(v)) for u in iota(a) for v in iota(b))
    )


# =============================================================================
# 4. Formula AST, Truth-Functional Evaluation & Supervaluation (Stage 2)
# =============================================================================

class Expr:
    """Base class for Isolation Logic expressions."""

    def eval(self, env: Mapping[str, Val]) -> Val:
        raise NotImplementedError

    def vars(self) -> set[str]:
        raise NotImplementedError

    def __invert__(self) -> Expr:
        return NotF(self)

    def __and__(self, other: Expr) -> Expr:
        return And(self, other)

    def __or__(self, other: Expr) -> Expr:
        return Or(self, other)

    def implies(self, other: Expr) -> Expr:
        return ImpK(self, other)


@dataclass(frozen=True)
class Var(Expr):
    name: str

    def eval(self, env: Mapping[str, Val]) -> Val:
        return env[self.name]

    def vars(self) -> set[str]:
        return {self.name}

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Const(Expr):
    value: Val

    def eval(self, env: Mapping[str, Val]) -> Val:
        return self.value

    def vars(self) -> set[str]:
        return set()

    def __str__(self) -> str:
        return str(self.value)


@dataclass(frozen=True)
class NotF(Expr):
    expr: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return not_f(self.expr.eval(env))

    def vars(self) -> set[str]:
        return self.expr.vars()

    def __str__(self) -> str:
        return f"¬{self.expr}"


@dataclass(frozen=True)
class And(Expr):
    left: Expr
    right: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return meet(self.left.eval(env), self.right.eval(env))

    def vars(self) -> set[str]:
        return self.left.vars() | self.right.vars()

    def __str__(self) -> str:
        return f"({self.left} ∧ {self.right})"


@dataclass(frozen=True)
class Or(Expr):
    left: Expr
    right: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return join(self.left.eval(env), self.right.eval(env))

    def vars(self) -> set[str]:
        return self.left.vars() | self.right.vars()

    def __str__(self) -> str:
        return f"({self.left} ∨ {self.right})"


@dataclass(frozen=True)
class ImpK(Expr):
    left: Expr
    right: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return imp_k(self.left.eval(env), self.right.eval(env))

    def vars(self) -> set[str]:
        return self.left.vars() | self.right.vars()

    def __str__(self) -> str:
        return f"({self.left} →_K {self.right})"


@dataclass(frozen=True)
class Unify(Expr):
    left: Expr
    right: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return unify(self.left.eval(env), self.right.eval(env))

    def vars(self) -> set[str]:
        return self.left.vars() | self.right.vars()

    def __str__(self) -> str:
        return f"unify({self.left}, {self.right})"


@dataclass(frozen=True)
class Pi(Expr):
    expr: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return pi(self.expr.eval(env))

    def vars(self) -> set[str]:
        return self.expr.vars()

    def __str__(self) -> str:
        return f"π({self.expr})"


@dataclass(frozen=True)
class Sigma(Expr):
    expr: Expr

    def eval(self, env: Mapping[str, Val]) -> Val:
        return sigma(self.expr.eval(env))

    def vars(self) -> set[str]:
        return self.expr.vars()

    def __str__(self) -> str:
        return f"σ({self.expr})"


def supervaluate(expr: Expr, env: Mapping[str, Val]) -> Val:
    """
    Correlated supervaluation (per Stage 2 variable correlation in §3.12.1.2):
    For variables valued Ind or T | F, enforces that repeated occurrences of the
    same propositional variable take the same classical pole in {F, T} simultaneously.
    """
    names = sorted(expr.vars())
    domains = [tuple(iota(env[n])) for n in names]
    poles: set[Val] = set()
    for combo in product(*domains):
        comp = dict(zip(names, combo))
        poles.add(pi(expr.eval(comp)))
    if poles == {Val.T}:
        return Val.T
    if poles == {Val.F}:
        return Val.F
    return Val.TF


def flatten_conjunction(expr: Expr) -> list[Expr]:
    if isinstance(expr, And):
        return flatten_conjunction(expr.left) + flatten_conjunction(expr.right)
    return [expr]


def weakest_links(expr: Expr, env: Mapping[str, Val]) -> list[tuple[str, Val, Val]]:
    """
    Weakest-link provenance diagnostic: when a conjunction evaluates below T,
    returns every conjunct whose projected value pulls the result to F or T | F.
    Each tuple is (subexpression string, raw value, projected value π(raw)).
    """
    overall = pi(expr.eval(env))
    if overall is Val.T:
        return []
    links: list[tuple[str, Val, Val]] = []
    for item in flatten_conjunction(expr):
        raw = item.eval(env)
        proj = pi(raw)
        if proj is overall:
            links.append((str(item), raw, proj))
    return links


# =============================================================================
# 5. Two-Stage Resolution Interface (Stage 1 Projection → Stage 2 Selection)
# =============================================================================

def stage1_project(val: Val) -> Val:
    """Stage 1: project Ind to the formal disjunctive commitment T | F (no pole chosen yet)."""
    return pi(val)


def stage2_resolve(
    val: Val,
    policy: Callable[[str], Val],
    label: str = "P",
) -> tuple[Val, Val]:
    """
    Stage 2: if Stage 1 yields T | F, apply an external contextual decision rule
    to select a terminal classical value in B_2 = {F, T}.
    Returns (Stage 1 projected value, Stage 2 terminal Boolean value).
    """
    projected = stage1_project(val)
    if projected in B2:
        return projected, projected
    decision = policy(label)
    if decision not in B2:
        raise ValueError(f"Stage 2 decision must belong to B_2 = {{F, T}}; received: {decision}")
    return projected, decision


# =============================================================================
# 6. Three Consequence Relations: K_3 (strict), LP (tolerant), ≤ (order)
# =============================================================================

def entails_k3(premises: Iterable[Expr], conclusion: Expr) -> bool:
    prem_list = list(premises)
    names = sorted(set().union(*(e.vars() for e in prem_list), conclusion.vars()))
    for combo in product(ALL_V, repeat=len(names)):
        env = dict(zip(names, combo))
        if all(pi(p.eval(env)) in DES_STRICT for p in prem_list):
            if pi(conclusion.eval(env)) not in DES_STRICT:
                return False
    return True


def entails_lp(premises: Iterable[Expr], conclusion: Expr) -> bool:
    prem_list = list(premises)
    names = sorted(set().union(*(e.vars() for e in prem_list), conclusion.vars()))
    for combo in product(ALL_V, repeat=len(names)):
        env = dict(zip(names, combo))
        if all(pi(p.eval(env)) in DES_TOLERANT for p in prem_list):
            if pi(conclusion.eval(env)) not in DES_TOLERANT:
                return False
    return True


def entails_order(premise: Expr, conclusion: Expr) -> bool:
    names = sorted(premise.vars() | conclusion.vars())
    for combo in product(ALL_V, repeat=len(names)):
        env = dict(zip(names, combo))
        if not l_leq(pi(premise.eval(env)), pi(conclusion.eval(env))):
            return False
    return True


def is_k3_tautology(expr: Expr) -> bool:
    return entails_k3([], expr)


def is_lp_tautology(expr: Expr) -> bool:
    return entails_lp([], expr)


# =============================================================================
# 7. Algebraic Laws & Metatheoretic Verification Suite
# =============================================================================

def is_info_monotone_unary(fn: Mapping[Val, Val]) -> bool:
    for a in LATTICE:
        for b in LATTICE:
            if info_leq(a, b) and not info_leq(fn[a], fn[b]):
                return False
    return True


def verify_algebra() -> None:
    """Exhaustively verifies all algebraic laws and metatheorems from §3.12.1."""
    # (1) Idempotence of π and cross-layer bijection π|_{V_dial} ↔ σ|_L
    assert all(pi(pi(x)) is pi(x) for x in ALL_V)
    assert all(sigma(pi(x)) is x for x in V_DIAL)
    assert all(pi(sigma(x)) is x for x in LATTICE)
    assert oppose(Val.IND) == frozenset({Val.F, Val.T})
    try:
        oppose(Val.T)
    except TypeError:
        pass
    else:
        raise AssertionError("oppose(T) must raise TypeError")

    # (2) Formal lattice L: bounded distributive De Morgan lattice & centered Kleene algebra
    for a in LATTICE:
        assert meet(a, a) is a and join(a, a) is a
        assert meet(a, Val.T) is a and join(a, Val.F) is a
        assert meet(a, Val.F) is Val.F and join(a, Val.T) is Val.T
        assert not_f(not_f(a)) is a
        for b in LATTICE:
            assert meet(a, b) is meet(b, a) and join(a, b) is join(b, a)
            assert meet(a, join(a, b)) is a and join(a, meet(a, b)) is a
            assert not_f(meet(a, b)) is join(not_f(a), not_f(b))
            assert not_f(join(a, b)) is meet(not_f(a), not_f(b))
            # Kalman's normality (Kleene) inequality: x ∧ ¬x ≤ T | F ≤ y ∨ ¬y
            assert l_leq(meet(a, not_f(a)), Val.TF)
            assert l_leq(Val.TF, join(b, not_f(b)))
            for c in LATTICE:
                assert meet(meet(a, b), c) is meet(a, meet(b, c))
                assert join(join(a, b), c) is join(a, join(b, c))
                assert meet(a, join(b, c)) is join(meet(a, b), meet(a, c))
                assert join(a, meet(b, c)) is meet(join(a, b), join(a, c))
    assert not_f(Val.TF) is Val.TF  # Centered (unique involutive center)

    # (3) Full universe V: 1-inflation along π (associativity/commutativity/distributivity/De Morgan
    #     hold strictly; idempotency/absorption/double negation hold up to projection π)
    for p in ALL_V:
        assert pi(meet(p, p)) is pi(p) and pi(join(p, p)) is pi(p)
        assert pi(not_f(not_f(p))) is pi(p)
        for q in ALL_V:
            assert meet(p, q) is meet(q, p) and join(p, q) is join(q, p)
            assert pi(meet(p, join(p, q))) is pi(p)
            assert not_f(meet(p, q)) is join(not_f(p), not_f(q))
            assert not_f(join(p, q)) is meet(not_f(p), not_f(q))
            for r in ALL_V:
                assert meet(meet(p, q), r) is meet(p, meet(q, r))
                assert join(join(p, q), r) is join(p, join(q, r))
                assert meet(p, join(q, r)) is join(meet(p, q), meet(p, r))
                assert join(p, meet(q, r)) is meet(join(p, q), join(p, r))
    assert meet(Val.IND, Val.IND) is Val.TF and not_f(not_f(Val.IND)) is Val.TF

    # (4) Minkowski elementwise set-lifting ι coincides identically with (∧, ∨, not_F) on L
    for a in LATTICE:
        assert minkowski_not(a) is not_f(a)
        for b in LATTICE:
            assert minkowski_meet(a, b) is meet(a, b)
            assert minkowski_join(a, b) is join(a, b)

    # (5) unify forms a commutative idempotent join-semilattice on V_dial with top Ind
    for a in V_DIAL:
        assert unify(a, a) is a
        assert unify(a, Val.IND) is Val.IND and unify(Val.IND, a) is Val.IND
        for b in V_DIAL:
            assert unify(a, b) is unify(b, a)
            for c in V_DIAL:
                assert unify(unify(a, b), c) is unify(a, unify(b, c))
    assert unify(Val.T, Val.F) is Val.IND and unify(Val.TF, Val.TF) is Val.IND

    # (6) Consequence relations: non-explosion & K_3 / LP signatures
    p, q = Var("P"), Var("Q")
    assert entails_lp([p, ~p], q) is False            # LP rejects explosion
    assert entails_order(p & ~p, q) is False          # Order-entailment rejects explosion
    assert entails_k3([p, ~p], q) is True             # Vacuously holds in K_3
    assert is_k3_tautology((p & ~p).implies(q)) is False
    assert is_k3_tautology(p | ~p) is False
    assert is_lp_tautology(p | ~p) is True
    assert entails_k3([p.implies(q), p], q) is True   # Modus ponens holds in K_3
    assert entails_lp([p.implies(q), p], q) is False  # Modus ponens fails in LP (P=Ind, Q=F)

    # (7) Truth-functional set-lifting vs. correlated supervaluation
    assert (p | ~p).eval({"P": Val.IND}) is Val.TF
    assert supervaluate(p | ~p, {"P": Val.IND}) is Val.T
    assert supervaluate(p & ~p, {"P": Val.IND}) is Val.F

    # (8) ⪯_info-monotonicity: Strengthened Liar operators NotDetTrue / DetTrue are undefinable in L
    assert is_info_monotone_unary({a: not_f(a) for a in LATTICE})
    for a in LATTICE:
        assert is_info_monotone_unary({b: meet(a, b) for b in LATTICE})
        assert is_info_monotone_unary({b: join(a, b) for b in LATTICE})
        assert is_info_monotone_unary({b: imp_k(a, b) for b in LATTICE})
        assert is_info_monotone_unary({b: imp_k(b, a) for b in LATTICE})
    for f_v, tf_v, t_v in product(LATTICE, repeat=3):
        psi = {Val.F: f_v, Val.TF: tf_v, Val.T: t_v}
        if is_info_monotone_unary(psi) and tf_v in B2:
            assert f_v is tf_v is t_v
    not_det_true = {Val.F: Val.T, Val.TF: Val.T, Val.T: Val.F}
    det_true = {Val.F: Val.F, Val.TF: Val.F, Val.T: Val.T}
    assert not is_info_monotone_unary(not_det_true)
    assert not is_info_monotone_unary(det_true)


# =============================================================================
# 8. Classical Applications from §3.12.2
# =============================================================================

def demo_applications() -> None:
    print("=== 1. The Trolley Problem (Two-Stage Normative Resolution) ===")
    v_util, v_deon = Val.T, Val.F
    v_p = unify(v_util, v_deon)
    s1_util, s2_util = stage2_resolve(v_p, lambda _: Val.T, "P")
    s1_deon, s2_deon = stage2_resolve(v_p, lambda _: Val.F, "P")
    print(f"Utilitarian ({v_util}) + Deontological ({v_deon}) -> unify = {v_p} -> Stage 1 π = {s1_util}")
    print(f"Stage 2 (aggregate life-preservation priority): {s2_util} (pull the lever)")
    print(f"Stage 2 (deontological non-maleficence priority): {s2_deon} (do not pull the lever)\n")

    print("=== 2. The Judge's Verdict / Insider Trading Case (with Weakest-Link Provenance) ===")
    p1, p2, p3, p4 = Var("P1"), Var("P2"), Var("P3"), Var("P4")
    env_case = {
        "P1": Val.T,    # Trades occurred shortly before announcement (proven)
        "P2": Val.T,    # Unusual insider communications occurred (proven)
        "P3": Val.IND,  # Direct proof of informational causation lacking
        "P4": Val.IND,  # Independent market-analysis defense neither confirmed nor refuted
    }
    c_pros = p1 & p2 & p3
    val_pros = c_pros.eval(env_case)
    links = weakest_links(c_pros, env_case)
    print(f"Prosecution conjunction {c_pros} = {val_pros}; ¬_F = {(~c_pros).eval(env_case)}; σ ascent = {sigma(val_pros)}")
    print(f"Weakest evidentiary links: {[(name, str(r), str(pr)) for name, r, pr in links]}")
    print(f"Defense proposition P4 = {p4.eval(env_case)}")
    _, criminal_verdict = stage2_resolve(val_pros, lambda _: Val.F, "C_pros")
    circumstantial_weight = 0.60
    _, civil_verdict = stage2_resolve(
        val_pros,
        lambda _: Val.T if circumstantial_weight > 0.50 else Val.F,
        "C_pros",
    )
    print(f"Criminal ('beyond a reasonable doubt'): {criminal_verdict} (Not Guilty)")
    print(f"Civil ('preponderance of the evidence', weight={circumstantial_weight:.2f}): {civil_verdict} (Civilly Liable)\n")

    print("=== 3. Paradox Diagnostics (Liar / Barber / Russell) ===")
    # Liar cross-layer fixed-point cycle
    liar = Val.IND
    step1 = pi(liar)
    step2 = not_f(step1)
    step3 = sigma(step2)
    print(f"Liar cycle: {liar} --π--> {step1} --not_F--> {step2} --σ--> {step3} (closed fixed point={step3 is liar})")

    # Barber Paradox: classical reductio ad absurdum
    barber_exists = Val.F
    print(f"Barber Paradox: barber exists = {barber_exists}, ¬∃b = {not_f(barber_exists)} (classical reductio, not Ind)")

    # Russell's Paradox: Regularity vs. naive-comprehension boundary violation
    regular_self_member = Val.F
    naive_r = unify(Val.T, Val.F)
    print(f"Russell's Paradox: legitimate set A∈A = {regular_self_member} (Regularity); naive comprehension R∈R = {naive_r} (boundary-violation diagnostic)")
    print(f"Non-explosion check: P, ¬_F P ⊨_LP Q ? {entails_lp([Var('P'), ~Var('P')], Var('Q'))}")


def main() -> None:
    verify_algebra()
    print("[OK] All algebraic axioms, Minkowski lifting, consequence relations, and ⪯_info-monotonicity checks from §3.12 passed!\n")
    demo_applications()


if __name__ == "__main__":
    main()