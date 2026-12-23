/-
  NFAT/IsolationLogic.lean
  Formalization of Chapter 3.12 (Isolation Logic):
    - Two-stratum universe V = V_dial ∪ L = {F, T, T|F, Ind}
    - Cross-layer retraction bijection π|_{V_dial} ↔ σ|_L and strictly typed oppose
    - Bounded distributive De Morgan lattice + Kalman normality + unique center (centered Kleene algebra) on L
    - 1-inflation (retract extension) laws on V
    - Minkowski set-lifting semantics ι equivalence on L
    - Dialectical unify join-semilattice on V_dial
    - Non-explosion (LP and ≤), K₃ / LP separation, Liar fixed point
    - ⪯_info-monotonicity and undefinability of Strengthened Liar operators (NotDetTrue / DetTrue)
-/

namespace NFAT.IsolationLogic

inductive Val where
  | F
  | T
  | TF
  | Ind
  deriving DecidableEq, Repr, BEq

def isDial : Val → Bool
  | .TF => false
  | _   => true

def isL : Val → Bool
  | .Ind => false
  | _    => true

def isB2 : Val → Bool
  | .F | .T => true
  | _       => false

def isTol : Val → Bool
  | .T | .TF | .Ind => true  -- π(x) ∈ {T, T|F}
  | .F              => false

def pi : Val → Val
  | .Ind => .TF
  | x    => x

def sigma : Val → Val
  | .TF => .Ind
  | x   => x

def opposeInd (x : Val) (_h : x = .Ind) : List Val := [.F, .T]

theorem opposeInd_spec (v : Val) :
    v ∈ opposeInd .Ind rfl ↔ (v = .F ∨ v = .T) := by
  unfold opposeInd
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h2 =>
      cases h2 with
      | head => exact Or.inr rfl
      | tail _ h3 => cases h3
  · intro h
    rcases h with rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)

def lOrd : Val → Nat
  | .F   => 0
  | .TF  => 1
  | .Ind => 1
  | .T   => 2

def lLeq (a b : Val) : Bool := lOrd a ≤ lOrd b

def infoLeq (a b : Val) : Bool :=
  let pa := pi a
  let pb := pi b
  pa == pb || pa == .TF

def notF : Val → Val
  | .F   => .T
  | .T   => .F
  | .TF  => .TF
  | .Ind => .TF

def meet (a b : Val) : Val :=
  match pi a, pi b with
  | .F, _  => .F
  | _,  .F => .F
  | .T, .T => .T
  | _,  _  => .TF

def join (a b : Val) : Val :=
  match pi a, pi b with
  | .T, _  => .T
  | _,  .T => .T
  | .F, .F => .F
  | _,  _  => .TF

def impK (a b : Val) : Val := join (notF a) b

def unify (a b : Val) : Val :=
  match sigma a, sigma b with
  | .F, .F => .F
  | .T, .T => .T
  | _,  _  => .Ind

-- =============================================================================
-- 1. Cross-layer retraction and bijection
-- =============================================================================

theorem pi_idem (x : Val) : pi (pi x) = pi x := by cases x <;> rfl
theorem sigma_idem (x : Val) : sigma (sigma x) = sigma x := by cases x <;> rfl

theorem sigma_pi_dial (x : Val) (hx : isDial x = true) : sigma (pi x) = x := by
  cases x <;> cases hx <;> rfl

theorem pi_sigma_L (x : Val) (hx : isL x = true) : pi (sigma x) = x := by
  cases x <;> cases hx <;> rfl

-- =============================================================================
-- 2. Formal lattice L: bounded distributive De Morgan lattice & centered Kleene algebra
-- =============================================================================

theorem L_idem (x : Val) (hx : isL x = true) : meet x x = x ∧ join x x = x := by
  cases x <;> cases hx <;> exact ⟨rfl, rfl⟩

theorem L_bounds (x : Val) (hx : isL x = true) :
    meet x .T = x ∧ join x .F = x ∧ meet x .F = .F ∧ join x .T = .T := by
  cases x <;> cases hx <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem L_absorb (x y : Val) (hx : isL x = true) (hy : isL y = true) :
    meet x (join x y) = x ∧ join x (meet x y) = x := by
  cases x <;> cases y <;> cases hx <;> cases hy <;> exact ⟨rfl, rfl⟩

theorem L_involution (x : Val) (hx : isL x = true) : notF (notF x) = x := by
  cases x <;> cases hx <;> rfl

theorem L_centered_unique (x : Val) (hx : isL x = true) : notF x = x ↔ x = .TF := by
  cases x <;> cases hx <;> decide

theorem L_kalman_normality (x y : Val) (hx : isL x = true) (hy : isL y = true) :
    lLeq (meet x (notF x)) .TF = true ∧ lLeq .TF (join y (notF y)) = true := by
  cases x <;> cases y <;> cases hx <;> cases hy <;> decide

-- =============================================================================
-- 3. Full universe V: 1-inflation (retract extension) along π
-- =============================================================================

theorem V_comm (x y : Val) : meet x y = meet y x ∧ join x y = join y x := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

theorem V_assoc (x y z : Val) :
    meet (meet x y) z = meet x (meet y z) ∧ join (join x y) z = join x (join y z) := by
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl⟩

theorem V_distrib (x y z : Val) :
    meet x (join y z) = join (meet x y) (meet x z) ∧
    join x (meet y z) = meet (join x y) (join x z) := by
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl⟩

theorem V_deMorgan (x y : Val) :
    notF (meet x y) = join (notF x) (notF y) ∧
    notF (join x y) = meet (notF x) (notF y) := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

theorem V_idem_mod_pi (x : Val) :
    pi (meet x x) = pi x ∧ pi (join x x) = pi x ∧ pi (notF (notF x)) = pi x := by
  cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem V_absorb_mod_pi (x y : Val) :
    pi (meet x (join x y)) = pi x ∧ pi (join x (meet x y)) = pi x := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

theorem V_strict_inflation_witness :
    meet .Ind .Ind = .TF ∧ meet .Ind .Ind ≠ .Ind ∧
    notF (notF .Ind) = .TF ∧ notF (notF .Ind) ≠ .Ind := by
  decide

-- =============================================================================
-- 4. Minkowski elementwise set-lifting semantics ι
-- =============================================================================

structure B2Set where
  hasF : Bool
  hasT : Bool
  deriving DecidableEq, Repr

def iota : Val → B2Set
  | .F   => ⟨true,  false⟩
  | .T   => ⟨false, true⟩
  | .TF  => ⟨true,  true⟩
  | .Ind => ⟨true,  true⟩

def fromIota : B2Set → Val
  | ⟨true,  false⟩ => .F
  | ⟨false, true⟩  => .T
  | _              => .TF

def mNot  (s : B2Set) : B2Set := ⟨s.hasT, s.hasF⟩
def mMeet (a b : B2Set) : B2Set := ⟨a.hasF || b.hasF, a.hasT && b.hasT⟩
def mJoin (a b : B2Set) : B2Set := ⟨a.hasF && b.hasF, a.hasT || b.hasT⟩

theorem minkowski_equiv (x y : Val) :
    fromIota (mNot (iota x)) = notF x ∧
    fromIota (mMeet (iota x) (iota y)) = meet x y ∧
    fromIota (mJoin (iota x) (iota y)) = join x y := by
  cases x <;> cases y <;> exact ⟨rfl, rfl, rfl⟩

-- =============================================================================
-- 5. Dialectical unify join-semilattice on V_dial
-- =============================================================================

theorem unify_idem (x : Val) (hx : isDial x = true) : unify x x = x := by
  cases x <;> cases hx <;> rfl

theorem unify_comm (x y : Val) : unify x y = unify y x := by
  cases x <;> cases y <;> rfl

theorem unify_assoc (x y z : Val) : unify (unify x y) z = unify x (unify y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem unify_absorbing_top (x : Val) : unify x .Ind = .Ind ∧ unify .Ind x = .Ind := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem unify_synthesis : unify .T .F = .Ind ∧ unify .F .T = .Ind ∧ unify .TF .TF = .Ind := by
  decide

-- =============================================================================
-- 6. Non-explosion, K₃ / LP signatures, Liar fixed point, and ⪯_info theorem
-- =============================================================================

theorem lp_non_explosive :
    ∃ vP vQ : Val, isTol vP = true ∧ isTol (notF vP) = true ∧ isTol vQ = false :=
  ⟨.Ind, .F, rfl, rfl, rfl⟩

theorem order_non_explosive :
    ∃ vP vQ : Val, lLeq (meet vP (notF vP)) vQ = false :=
  ⟨.Ind, .F, by decide⟩

theorem k3_explosion_cond_fails : impK (meet .Ind (notF .Ind)) .F = .TF := rfl
theorem lp_modus_ponens_fails :
    isTol .Ind = true ∧ isTol (impK .Ind .F) = true ∧ isTol .F = false := by decide

theorem liar_fixed_point_cycle :
    sigma (notF (pi .Ind)) = .Ind ∧ notF .F ≠ .F ∧ notF .T ≠ .T := by decide

-- Every primitive operator on L is ⪯_info-monotone
theorem notF_info_monotone (a b : Val) (h : infoLeq a b = true) :
    infoLeq (notF a) (notF b) = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem meet_info_monotone (a1 a2 b1 b2 : Val)
    (h1 : infoLeq a1 a2 = true) (h2 : infoLeq b1 b2 = true) :
    infoLeq (meet a1 b1) (meet a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases h1 <;> cases h2 <;> rfl

theorem join_info_monotone (a1 a2 b1 b2 : Val)
    (h1 : infoLeq a1 a2 = true) (h2 : infoLeq b1 b2 = true) :
    infoLeq (join a1 b1) (join a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases h1 <;> cases h2 <;> rfl

theorem impK_info_monotone (a1 a2 b1 b2 : Val)
    (h1 : infoLeq a1 a2 = true) (h2 : infoLeq b1 b2 = true) :
    infoLeq (impK a1 b1) (impK a2 b2) = true :=
  join_info_monotone (notF a1) (notF a2) b1 b2 (notF_info_monotone a1 a2 h1) h2

-- Metatheorem (§3.12.2.3): Any ⪯_info-monotone ψ : L → L with ψ(T|F) ∈ {F, T} is constant.
theorem info_monotone_collapse (psi : Val → Val)
    (hL    : ∀ x, isL x = true → isL (psi x) = true)
    (hmono : ∀ a b, isL a = true → isL b = true → infoLeq a b = true → infoLeq (psi a) (psi b) = true)
    (hdet  : psi .TF = .F ∨ psi .TF = .T) :
    psi .F = psi .TF ∧ psi .T = psi .TF := by
  have hF := hmono .TF .F rfl rfl rfl
  have hT := hmono .TF .T rfl rfl rfl
  have hLF := hL .F rfl
  have hLT := hL .T rfl
  rcases hdet with hf | ht
  · rw [hf] at hF hT
    constructor
    · rw [hf]; cases hpf : psi .F <;> rw [hpf] at hF hLF <;> cases hF <;> cases hLF <;> rfl
    · rw [hf]; cases hpt : psi .T <;> rw [hpt] at hT hLT <;> cases hT <;> cases hLT <;> rfl
  · rw [ht] at hF hT
    constructor
    · rw [ht]; cases hpf : psi .F <;> rw [hpf] at hF hLF <;> cases hF <;> cases hLF <;> rfl
    · rw [ht]; cases hpt : psi .T <;> rw [hpt] at hT hLT <;> cases hT <;> cases hLT <;> rfl

-- Revenge Liar exclusion operators NotDetTrue & DetTrue violate ⪯_info-monotonicity.
def notDetTrue : Val → Val
  | .T => .F
  | _  => .T

def detTrue : Val → Val
  | .T => .T
  | _  => .F

theorem notDetTrue_not_monotone :
    infoLeq .TF .T = true ∧ infoLeq (notDetTrue .TF) (notDetTrue .T) = false := by decide

theorem detTrue_not_monotone :
    infoLeq .TF .T = true ∧ infoLeq (detTrue .TF) (detTrue .T) = false := by decide

end NFAT.IsolationLogic