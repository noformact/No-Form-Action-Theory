/-
  NFAT/GeneticCode.lean
  Formalization of Chapter 5.2 (The Biological Code as Ontological Recursion):
    - Exact Eisenstein integer ring ℤ[ω] (ω² + ω + 1 = 0) for A₄ character theory
    - Orthogonality and completeness of A₄ irreps {1, 1', 1'', 3} (1²+1²+1²+3² = 12)
    - Exterior powers Λⁿ(ρ)↓_{A₄} (Theorems V.1, V.2, V.3): n = 3 is UNIQUE
    - Full 64D cube ρ⊗³↓_{A₄} = 6·1 ⊕ 5·1' ⊕ 5·1'' ⊕ 16·3
    - Frobenius–Schur indicators and realification: 5·1_ℝ ⊕ 5·2_ℝ ⊕ 15·3_ℝ -> 5 + 15 = 20
    - Full S₄ character check separating parity-odd Start 1'_{S₄} from 5·1_{S₄} (Remark V.7)
    - Biochemical Klein four-group V_chem ≅ V₄ and Leu / Arg / Ser prefix bridges (Theorem V.5)
-/

namespace NFAT.GeneticCode

-- =============================================================================
-- 1. Exact Eisenstein integers ℤ[ω], representing a + b·ω where ω² + ω + 1 = 0
-- =============================================================================

structure Eis where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eis

def zero : Eis := ⟨0, 0⟩
def one  : Eis := ⟨1, 0⟩
def w    : Eis := ⟨0, 1⟩      -- ω
def w2   : Eis := ⟨-1, -1⟩    -- ω² = -1 - ω

def ofInt (n : Int) : Eis := ⟨n, 0⟩
def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩

theorem w_minimal_poly : add (add w2 w) one = zero := by decide
theorem w_sq : mul w w = w2 := by decide
theorem w_cube : mul w2 w = one := by decide
theorem conj_w : conj w = w2 := by decide
theorem conj_w2 : conj w2 = w := by decide

end Eis

-- =============================================================================
-- 2. A₄ conjugacy classes and irreducible characters
-- =============================================================================

inductive A4Class where
  | id   -- size 1
  | dt   -- (12)(34), size 3
  | c3p  -- (123), size 4
  | c3m  -- (132), size 4
  deriving DecidableEq, Repr

def a4Size : A4Class → Int
  | .id  => 1
  | .dt  => 3
  | .c3p => 4
  | .c3m => 4

def a4Sq : A4Class → A4Class
  | .id  => .id
  | .dt  => .id
  | .c3p => .c3m
  | .c3m => .c3p

def a4Cube : A4Class → A4Class
  | .id  => .id
  | .dt  => .dt
  | .c3p => .id
  | .c3m => .id

def a4Inner12 (χ₁ χ₂ : A4Class → Eis) : Eis :=
  let term (g : A4Class) := Eis.mul (Eis.ofInt (a4Size g)) (Eis.mul (Eis.conj (χ₁ g)) (χ₂ g))
  Eis.add (Eis.add (term .id) (term .dt)) (Eis.add (term .c3p) (term .c3m))

def a4FS12 (χ : A4Class → Eis) : Eis :=
  let term (g : A4Class) := Eis.mul (Eis.ofInt (a4Size g)) (χ (a4Sq g))
  Eis.add (Eis.add (term .id) (term .dt)) (Eis.add (term .c3p) (term .c3m))

def chi1A4 : A4Class → Eis := fun _ => Eis.one

def chi1pA4 : A4Class → Eis
  | .id  => Eis.one
  | .dt  => Eis.one
  | .c3p => Eis.w
  | .c3m => Eis.w2

def chi1ppA4 : A4Class → Eis
  | .id  => Eis.one
  | .dt  => Eis.one
  | .c3p => Eis.w2
  | .c3m => Eis.w

def chi3A4 : A4Class → Eis
  | .id  => Eis.ofInt 3
  | .dt  => Eis.ofInt (-1)
  | .c3p => Eis.zero
  | .c3m => Eis.zero

theorem a4_group_order : a4Size .id + a4Size .dt + a4Size .c3p + a4Size .c3m = 12 := by decide

theorem a4_irrep_orthogonality :
    a4Inner12 chi1A4   chi1A4   = Eis.ofInt 12 ∧
    a4Inner12 chi1pA4  chi1pA4  = Eis.ofInt 12 ∧
    a4Inner12 chi1ppA4 chi1ppA4 = Eis.ofInt 12 ∧
    a4Inner12 chi3A4   chi3A4   = Eis.ofInt 12 ∧
    a4Inner12 chi1A4   chi1pA4  = Eis.zero ∧
    a4Inner12 chi1A4   chi1ppA4 = Eis.zero ∧
    a4Inner12 chi1A4   chi3A4   = Eis.zero ∧
    a4Inner12 chi1pA4  chi1ppA4 = Eis.zero ∧
    a4Inner12 chi1pA4  chi3A4   = Eis.zero ∧
    a4Inner12 chi1ppA4 chi3A4   = Eis.zero := by
  decide

-- Frobenius–Schur indicators (Lemma V.1): 1, 3 are real (+1); 1', 1'' are complex (0)
theorem a4_frobenius_schur :
    a4FS12 chi1A4   = Eis.ofInt 12 ∧
    a4FS12 chi1pA4  = Eis.zero ∧
    a4FS12 chi1ppA4 = Eis.zero ∧
    a4FS12 chi3A4   = Eis.ofInt 12 := by
  decide

-- =============================================================================
-- 3. Permutation module ρ = 1 ⊕ 3 and exterior powers Λⁿ(ρ)↓_{A₄}
-- =============================================================================

def chiRhoInt : A4Class → Int
  | .id  => 4
  | .dt  => 0
  | .c3p => 1
  | .c3m => 1

def chiRhoA4 (g : A4Class) : Eis := Eis.ofInt (chiRhoInt g)

theorem rho_decomp_A4 (g : A4Class) : chiRhoA4 g = Eis.add (chi1A4 g) (chi3A4 g) := by
  cases g <;> decide

-- Exterior-power character formulas via Newton identities on χ_ρ:
def chiLamA4 (n : Nat) (g : A4Class) : Eis :=
  match n with
  | 0 => Eis.one
  | 1 => chiRhoA4 g
  | 2 => Eis.ofInt ((chiRhoInt g * chiRhoInt g - chiRhoInt (a4Sq g)) / 2)
  | 3 => Eis.ofInt ((chiRhoInt g * chiRhoInt g * chiRhoInt g
                     - 3 * chiRhoInt g * chiRhoInt (a4Sq g)
                     + 2 * chiRhoInt (a4Cube g)) / 6)
  | 4 =>
    let l1 := chiRhoInt g
    let l2 := (l1 * l1 - chiRhoInt (a4Sq g)) / 2
    let l3 := (l1 * l1 * l1 - 3 * l1 * chiRhoInt (a4Sq g) + 2 * chiRhoInt (a4Cube g)) / 6
    let g4 := a4Sq (a4Sq g)
    Eis.ofInt ((l1 * l3 - chiRhoInt (a4Sq g) * l2 + chiRhoInt (a4Cube g) * l1 - chiRhoInt g4) / 4)
  | _ + 5 => Eis.zero

def dimLam (n : Nat) : Nat := (chiLamA4 n .id).a.toNat
def dimBulk (n : Nat) : Nat := 4 ^ n - dimLam n
def mult1A4 (n : Nat) : Int := (a4Inner12 (chiLamA4 n) chi1A4).a / 12
def mult3A4 (n : Nat) : Int := (a4Inner12 (chiLamA4 n) chi3A4).a / 12

-- Theorem V.1 (n = 2): 0 Start scalars, 2 Stop vectors
theorem theorem_V1_doublet_impossible :
    a4Inner12 (chiLamA4 2) chi1A4   = Eis.zero ∧
    a4Inner12 (chiLamA4 2) chi1pA4  = Eis.zero ∧
    a4Inner12 (chiLamA4 2) chi1ppA4 = Eis.zero ∧
    a4Inner12 (chiLamA4 2) chi3A4   = Eis.ofInt 24 := by
  decide

-- Theorem V.2 (n = 4): 1 Start scalar, 0 Stop vectors
theorem theorem_V2_quadruplet_impossible :
    a4Inner12 (chiLamA4 4) chi1A4   = Eis.ofInt 12 ∧
    a4Inner12 (chiLamA4 4) chi1pA4  = Eis.zero ∧
    a4Inner12 (chiLamA4 4) chi1ppA4 = Eis.zero ∧
    a4Inner12 (chiLamA4 4) chi3A4   = Eis.zero := by
  decide

-- Theorem V.3 (n = 3): exactly 1 Start scalar + 1 three-dim Stop vector, bulk = 60
theorem theorem_V3_triplet_exact :
    a4Inner12 (chiLamA4 3) chi1A4   = Eis.ofInt 12 ∧
    a4Inner12 (chiLamA4 3) chi1pA4  = Eis.zero ∧
    a4Inner12 (chiLamA4 3) chi1ppA4 = Eis.zero ∧
    a4Inner12 (chiLamA4 3) chi3A4   = Eis.ofInt 12 ∧
    dimBulk 3 = 60 := by
  decide

-- Principle V.2 predicate for word length n ≥ 1
def satisfiesBoundaryPrinciple (n : Nat) : Bool :=
  (n ≥ 1) && (mult1A4 n ≥ 1) && (mult3A4 n ≥ 1) && (dimBulk n > 0)

theorem unique_triplet_horizon (n : Nat) :
    satisfiesBoundaryPrinciple n = true ↔ n = 3 := by
  match n with
  | 0     => decide
  | 1     => decide
  | 2     => decide
  | 3     => decide
  | 4     => decide
  | k + 5 =>
    constructor
    · intro h
      have hzero : chiLamA4 (k + 5) = fun _ => Eis.zero := rfl
      simp only [satisfiesBoundaryPrinciple, mult1A4, hzero, a4Inner12, Eis.conj, Eis.mul, Eis.add,
                 Eis.zero, Eis.ofInt, a4Size] at h
      cases h
    · intro h; omega

-- =============================================================================
-- 4. Full 64D cube ρ⊗³↓_{A₄} and realification: 5 + 15 = 20 (Lemma V.1)
-- =============================================================================

def chiCubeA4 (g : A4Class) : Eis :=
  let c := chiRhoInt g
  Eis.ofInt (c * c * c)

theorem cube_decomp_A4 :
    a4Inner12 chiCubeA4 chi1A4   = Eis.ofInt (6 * 12) ∧
    a4Inner12 chiCubeA4 chi1pA4  = Eis.ofInt (5 * 12) ∧
    a4Inner12 chiCubeA4 chi1ppA4 = Eis.ofInt (5 * 12) ∧
    a4Inner12 chiCubeA4 chi3A4   = Eis.ofInt (16 * 12) ∧
    6 + 5 + 5 + 16 * 3 = 64 := by
  decide

-- Bulk after subtracting Λ³ = 1·1 ⊕ 1·3:
-- Over ℂ: 5·1 ⊕ 5·1' ⊕ 5·1'' ⊕ 15·3  (dim 60)
-- Over ℝ: 5·1_ℝ ⊕ 5·2_ℝ ⊕ 15·3_ℝ     (dim 5 + 10 + 45 = 60)
-- Excluding 5·2_ℝ yields 5 + 15 = 20 real canonical amino-acid slots.
theorem realification_20_slots :
    let m1  := 6 - 1
    let m1p := 5 - 0
    let m1pp := 5 - 0
    let m3  := 16 - 1
    m1 = 5 ∧ m1p = m1pp ∧ m1p = 5 ∧ m3 = 15 ∧
    m1 * 1 + m1p * 2 + m3 * 3 = 60 ∧
    m1 + m3 = 20 := by
  decide

-- =============================================================================
-- 5. Full S₄ parity check separating exterior Start 1'_{S₄} from bulk 5·1_{S₄} (Remark V.7)
-- =============================================================================

inductive S4Class where
  | id   -- size 1
  | c2   -- (12), size 6
  | dt   -- (12)(34), size 3
  | c3   -- (123), size 8
  | c4   -- (1234), size 6
  deriving DecidableEq, Repr

def s4Size : S4Class → Int
  | .id => 1 | .c2 => 6 | .dt => 3 | .c3 => 8 | .c4 => 6

def s4Sq : S4Class → S4Class
  | .id => .id | .c2 => .id | .dt => .id | .c3 => .c3 | .c4 => .dt

def s4Cube : S4Class → S4Class
  | .id => .id | .c2 => .c2 | .dt => .dt | .c3 => .id | .c4 => .c4

def s4Inner24 (χ₁ χ₂ : S4Class → Int) : Int :=
  s4Size .id * χ₁ .id * χ₂ .id +
  s4Size .c2 * χ₁ .c2 * χ₂ .c2 +
  s4Size .dt * χ₁ .dt * χ₂ .dt +
  s4Size .c3 * χ₁ .c3 * χ₂ .c3 +
  s4Size .c4 * χ₁ .c4 * χ₂ .c4

def chi1S4  : S4Class → Int := fun _ => 1
def chi1pS4 : S4Class → Int | .id => 1 | .c2 => -1 | .dt => 1 | .c3 => 1 | .c4 => -1
def chi2S4  : S4Class → Int | .id => 2 | .c2 => 0 | .dt => 2 | .c3 => -1 | .c4 => 0
def chi3S4  : S4Class → Int | .id => 3 | .c2 => 1 | .dt => -1 | .c3 => 0 | .c4 => -1
def chi3pS4 : S4Class → Int | .id => 3 | .c2 => -1 | .dt => -1 | .c3 => 0 | .c4 => 1

def chiRhoS4 (c : S4Class) : Int := chi1S4 c + chi3S4 c
def chiCubeS4 (c : S4Class) : Int := chiRhoS4 c * chiRhoS4 c * chiRhoS4 c
def chiLam3S4 (c : S4Class) : Int :=
  (chiCubeS4 c - 3 * chiRhoS4 c * chiRhoS4 (s4Sq c) + 2 * chiRhoS4 (s4Cube c)) / 6

-- Remark V.7: ρ⊗³ ≅_S₄ 5·1 ⊕ 1·1' ⊕ 5·2 ⊕ 10·3 ⊕ 6·3', and Λ³(ρ) ≅_S₄ 1' ⊕ 3'
theorem s4_parity_separation_start :
    s4Inner24 chiCubeS4 chi1S4  = 5 * 24 ∧
    s4Inner24 chiCubeS4 chi1pS4 = 1 * 24 ∧
    s4Inner24 chiCubeS4 chi2S4  = 5 * 24 ∧
    s4Inner24 chiCubeS4 chi3S4  = 10 * 24 ∧
    s4Inner24 chiCubeS4 chi3pS4 = 6 * 24 ∧
    s4Inner24 chiLam3S4 chi1S4  = 0 ∧
    s4Inner24 chiLam3S4 chi1pS4 = 1 * 24 ∧
    s4Inner24 chiLam3S4 chi3S4  = 0 ∧
    s4Inner24 chiLam3S4 chi3pS4 = 1 * 24 ∧
    5 + 1 + 5 * 2 + 10 * 3 + 6 * 3 = 64 := by
  decide

-- =============================================================================
-- 6. Biochemical Klein four-group V_chem ≅ V₄ and 6-fold bridges (Theorem V.5)
-- =============================================================================

inductive Base where
  | A | G | C | T  -- T stands for U in mRNA
  deriving DecidableEq, Repr

def g1 : Base → Base | .A => .G | .G => .A | .C => .T | .T => .C  -- R/Y (ring size)
def g2 : Base → Base | .A => .C | .C => .A | .G => .T | .T => .G  -- M/K (amino/keto)
def g3 : Base → Base | .A => .T | .T => .A | .G => .C | .C => .G  -- S/W (H-bond enthalpy)

theorem v_chem_group_laws (b : Base) :
    g1 (g1 b) = b ∧ g2 (g2 b) = b ∧ g3 (g3 b) = b ∧
    g1 (g2 b) = g3 b ∧ g2 (g3 b) = g1 b ∧ g3 (g1 b) = g2 b ∧
    g2 (g1 b) = g3 b ∧ g3 (g2 b) = g1 b ∧ g1 (g3 b) = g2 b := by
  cases b <;> decide

theorem v_chem_three_nonid :
    g1 .A ≠ .A ∧ g2 .A ≠ .A ∧ g3 .A ≠ .A ∧
    g1 .A ≠ g2 .A ∧ g2 .A ≠ g3 .A ∧ g1 .A ≠ g3 .A := by
  decide

-- Exact prefix-box bridges for the 3 six-fold degenerate amino acids (Leu, Arg, Ser)
theorem sixfold_bridges :
    -- Leu: CUN ↔ UUR via g₁ ⊗ id on (Pos1, Pos2)
    (g1 .C, Base.T) = (Base.T, Base.T) ∧ (g1 .T, Base.T) = (Base.C, Base.T) ∧
    -- Arg: CGN ↔ AGR via g₂ ⊗ id on (Pos1, Pos2)
    (g2 .C, Base.G) = (Base.A, Base.G) ∧ (g2 .A, Base.G) = (Base.C, Base.G) ∧
    -- Ser: UCN ↔ AGY via g₃ ⊗ g₃ (diagonal two-position Hamming jump)
    (g3 .T, g3 .C) = (Base.A, Base.G) ∧ (g3 .A, g3 .G) = (Base.T, Base.C) := by
  decide

end NFAT.GeneticCode