/-
  NFAT/ThueMorse.lean
  Formalization of Remark III.14 (ZFC Well-Foundedness of Group Iteration via Thue–Morse Substitutions):
    - Binary Thue–Morse sequence tm : ℕ → Bool (0, 1, 1, 0, 1, 0, 0, 1, ...)
      via kernel-reducible structural recursion (tmAux) + fuel-independence proof (tmAux_irrel)
    - Substitutions σ₁, σ₂, σ₃ : V₄ → V₄ × V₄ (homomorphisms, injective, prolongable)
    - Length 2ⁿ and strict prefix-chain stability (convergence in product topology V₄^ℕ)
    - Unified injective homomorphism Φ : V₄ × V₄ ↪ (ℕ → V₄) recovering σ₁, σ₂, σ₃ fixed points
    - Verification of identity ([a,b],[c]) + independence ([c,a],[b]) = ([b,c],[a]) (change)
-/

import NFAT.Groups

namespace NFAT.ThueMorse

open NFAT.Groups

-- =============================================================================
-- 1. Binary Thue–Morse sequence t : ℕ → Bool (kernel-reducible definition)
-- =============================================================================

def tmAux : Nat → Nat → Bool
  | 0,     _ => false
  | _,     0 => false
  | f + 1, n =>
    let prev := tmAux f (n / 2)
    match n % 2 with
    | 0 => prev
    | _ => !prev

def tm (n : Nat) : Bool := tmAux n n

theorem tmAux_irrel (f1 f2 n : Nat) (h1 : n ≤ f1) (h2 : n ≤ f2) :
    tmAux f1 n = tmAux f2 n := by
  induction f1 generalizing f2 n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> rfl
  | succ k ih =>
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ j =>
      cases n with
      | zero => rfl
      | succ m =>
        have hlt1 : (m + 1) / 2 ≤ k := by omega
        have hlt2 : (m + 1) / 2 ≤ j := by omega
        have heq := ih j ((m + 1) / 2) hlt1 hlt2
        change (match (m + 1) % 2 with
          | 0 => tmAux k ((m + 1) / 2)
          | _ => !(tmAux k ((m + 1) / 2))) =
          (match (m + 1) % 2 with
          | 0 => tmAux j ((m + 1) / 2)
          | _ => !(tmAux j ((m + 1) / 2)))
        rw [heq]

theorem tm_even (m : Nat) : tm (2 * m) = tm m := by
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hle1 : k + 1 ≤ 2 * k + 1 := by omega
    have hle2 : k + 1 ≤ k + 1 := Nat.le_refl _
    unfold tm
    rw [h1]
    change (match (2 * k + 1 + 1) % 2 with
      | 0 => tmAux (2 * k + 1) ((2 * k + 1 + 1) / 2)
      | _ => !(tmAux (2 * k + 1) ((2 * k + 1 + 1) / 2))) = tmAux (k + 1) (k + 1)
    rw [hmod, hdiv]
    exact tmAux_irrel (2 * k + 1) (k + 1) (k + 1) hle1 hle2

theorem tm_odd (m : Nat) : tm (2 * m + 1) = !(tm m) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hle1 : m ≤ 2 * m := by omega
  have hle2 : m ≤ m := Nat.le_refl _
  unfold tm
  change (match (2 * m + 1) % 2 with
    | 0 => tmAux (2 * m) ((2 * m + 1) / 2)
    | _ => !(tmAux (2 * m) ((2 * m + 1) / 2))) = !(tmAux m m)
  rw [hmod, hdiv]
  exact congrArg Bool.not (tmAux_irrel (2 * m) m m hle1 hle2)

theorem tm_prefix_8 :
    [tm 0, tm 1, tm 2, tm 3, tm 4, tm 5, tm 6, tm 7] =
    [false, true, true, false, true, false, false, true] := by
  rfl

-- =============================================================================
-- 2. The three canonical prolongable substitution homomorphisms σ₁, σ₂, σ₃
-- =============================================================================

def sigma1 : V4 → V4 × V4
  | .e => (.e, .e)
  | .a => (.a, .c)
  | .b => (.b, .b)
  | .c => (.c, .a)

def sigma2 : V4 → V4 × V4
  | .e => (.e, .e)
  | .a => (.a, .a)
  | .b => (.b, .c)
  | .c => (.c, .b)

def sigma3 : V4 → V4 × V4
  | .e => (.e, .e)
  | .a => (.a, .b)
  | .b => (.b, .a)
  | .c => (.c, .c)

theorem sigma1_hom (x y : V4) :
    sigma1 (V4.mul x y) = (V4.mul (sigma1 x).1 (sigma1 y).1, V4.mul (sigma1 x).2 (sigma1 y).2) := by
  cases x <;> cases y <;> rfl

theorem sigma2_hom (x y : V4) :
    sigma2 (V4.mul x y) = (V4.mul (sigma2 x).1 (sigma2 y).1, V4.mul (sigma2 x).2 (sigma2 y).2) := by
  cases x <;> cases y <;> rfl

theorem sigma3_hom (x y : V4) :
    sigma3 (V4.mul x y) = (V4.mul (sigma3 x).1 (sigma3 y).1, V4.mul (sigma3 x).2 (sigma3 y).2) := by
  cases x <;> cases y <;> rfl

theorem sigma1_prolong (x : V4) : (sigma1 x).1 = x := by cases x <;> rfl
theorem sigma2_prolong (x : V4) : (sigma2 x).1 = x := by cases x <;> rfl
theorem sigma3_prolong (x : V4) : (sigma3 x).1 = x := by cases x <;> rfl

theorem sigma1_inj (x y : V4) (h : sigma1 x = sigma1 y) : x = y := by
  rw [← sigma1_prolong x, ← sigma1_prolong y, h]
theorem sigma2_inj (x y : V4) (h : sigma2 x = sigma2 y) : x = y := by
  rw [← sigma2_prolong x, ← sigma2_prolong y, h]
theorem sigma3_inj (x y : V4) (h : sigma3 x = sigma3 y) : x = y := by
  rw [← sigma3_prolong x, ← sigma3_prolong y, h]

-- =============================================================================
-- 3. Finite-depth word iteration, length 2ⁿ, and strict prefix stability
-- =============================================================================

def expandPair (σ : V4 → V4 × V4) : List V4 → List V4
  | []      => []
  | v :: vs => (σ v).1 :: (σ v).2 :: expandPair σ vs

def iterSub (σ : V4 → V4 × V4) : Nat → V4 → List V4
  | 0,     x => [x]
  | n + 1, x => expandPair σ (iterSub σ n x)

theorem expandPair_length (σ : V4 → V4 × V4) (l : List V4) :
    (expandPair σ l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [expandPair, List.length_cons, ih]
    omega

theorem expandPair_append (σ : V4 → V4 × V4) (xs ys : List V4) :
    expandPair σ (xs ++ ys) = expandPair σ xs ++ expandPair σ ys := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.cons_append, expandPair, ih]

theorem iterSub_length (σ : V4 → V4 × V4) (n : Nat) (x : V4) :
    (iterSub σ n x).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [iterSub, expandPair_length, ih, Nat.pow_succ]
    omega

theorem iterSub_prefix (σ : V4 → V4 × V4) (hprolong : ∀ v, (σ v).1 = v) (n : Nat) (x : V4) :
    ∃ rest : List V4, iterSub σ (n + 1) x = iterSub σ n x ++ rest := by
  induction n with
  | zero =>
    refine ⟨[(σ x).2], ?_⟩
    simp only [iterSub, expandPair, hprolong, List.singleton_append]
  | succ k ih =>
    obtain ⟨rest, hr⟩ := ih
    refine ⟨expandPair σ rest, ?_⟩
    show expandPair σ (iterSub σ (k + 1) x) = expandPair σ (iterSub σ k x) ++ expandPair σ rest
    rw [hr, expandPair_append]

theorem sigma1_ca_prefix_8 :
    iterSub sigma1 3 .c = [.c, .a, .a, .c, .a, .c, .c, .a] := by decide

theorem sigma1_ac_prefix_8 :
    iterSub sigma1 3 .a = [.a, .c, .c, .a, .c, .a, .a, .c] := by decide

-- =============================================================================
-- 4. Unified injective homomorphism Φ : V₄ × V₄ ↪ (ℕ → V₄)
-- =============================================================================

def scaleBool : Bool → V4 → V4
  | false, _ => .e
  | true,  x => x

def phi (p : V4 × V4) (m : Nat) : V4 :=
  V4.mul p.1 (scaleBool (tm m) (V4.mul p.1 p.2))

theorem phi_eval_false (p : V4 × V4) (m : Nat) (h : tm m = false) : phi p m = p.1 := by
  unfold phi
  rw [h]
  exact V4.mul_one p.1

theorem phi_eval_true (p : V4 × V4) (m : Nat) (h : tm m = true) : phi p m = p.2 := by
  unfold phi
  rw [h]
  show V4.mul p.1 (V4.mul p.1 p.2) = p.2
  rw [← V4.mul_assoc, V4.mul_self, V4.one_mul]

theorem phi_0 (p : V4 × V4) : phi p 0 = p.1 := phi_eval_false p 0 rfl
theorem phi_1 (p : V4 × V4) : phi p 1 = p.2 := phi_eval_true p 1 rfl

theorem phi_hom (p q : V4 × V4) (m : Nat) :
    phi (V4.mul p.1 q.1, V4.mul p.2 q.2) m = V4.mul (phi p m) (phi q m) := by
  cases h : tm m
  · rw [phi_eval_false _ m h, phi_eval_false _ m h, phi_eval_false _ m h]
  · rw [phi_eval_true _ m h, phi_eval_true _ m h, phi_eval_true _ m h]

theorem phi_inj (p q : V4 × V4) (h : ∀ m, phi p m = phi q m) : p = q := by
  have h1 : p.1 = q.1 := by rw [← phi_0 p, ← phi_0 q, h 0]
  have h2 : p.2 = q.2 := by rw [← phi_1 p, ← phi_1 q, h 1]
  exact Prod.ext h1 h2

-- Exact fixed-point equations in V₄^ℕ recovering σ₁, σ₂, σ₃ simultaneously
theorem phi_fixed_sigma1 (x : V4) (m : Nat) :
    phi (sigma1 x) (2 * m)     = (sigma1 (phi (sigma1 x) m)).1 ∧
    phi (sigma1 x) (2 * m + 1) = (sigma1 (phi (sigma1 x) m)).2 := by
  constructor
  · cases h : tm m
    · rw [phi_eval_false _ _ (by rw [tm_even, h]), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_true  _ _ (by rw [tm_even, h]), phi_eval_true  _ _ h]; cases x <;> rfl
  · cases h : tm m
    · rw [phi_eval_true  _ _ (by rw [tm_odd, h]; rfl), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_false _ _ (by rw [tm_odd, h]; rfl), phi_eval_true  _ _ h]; cases x <;> rfl

theorem phi_fixed_sigma2 (x : V4) (m : Nat) :
    phi (sigma2 x) (2 * m)     = (sigma2 (phi (sigma2 x) m)).1 ∧
    phi (sigma2 x) (2 * m + 1) = (sigma2 (phi (sigma2 x) m)).2 := by
  constructor
  · cases h : tm m
    · rw [phi_eval_false _ _ (by rw [tm_even, h]), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_true  _ _ (by rw [tm_even, h]), phi_eval_true  _ _ h]; cases x <;> rfl
  · cases h : tm m
    · rw [phi_eval_true  _ _ (by rw [tm_odd, h]; rfl), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_false _ _ (by rw [tm_odd, h]; rfl), phi_eval_true  _ _ h]; cases x <;> rfl

theorem phi_fixed_sigma3 (x : V4) (m : Nat) :
    phi (sigma3 x) (2 * m)     = (sigma3 (phi (sigma3 x) m)).1 ∧
    phi (sigma3 x) (2 * m + 1) = (sigma3 (phi (sigma3 x) m)).2 := by
  constructor
  · cases h : tm m
    · rw [phi_eval_false _ _ (by rw [tm_even, h]), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_true  _ _ (by rw [tm_even, h]), phi_eval_true  _ _ h]; cases x <;> rfl
  · cases h : tm m
    · rw [phi_eval_true  _ _ (by rw [tm_odd, h]; rfl), phi_eval_false _ _ h]; cases x <;> rfl
    · rw [phi_eval_false _ _ (by rw [tm_odd, h]; rfl), phi_eval_true  _ _ h]; cases x <;> rfl

-- Remark III.14 Item 1: identity([a,b],[c]) + independence([c,a],[b]) = ([b,c],[a]) (change)
-- inside the well-founded product space V₄^ℕ × V₄^ℕ
theorem identity_plus_independence_eq_change (m : Nat) :
    V4.mul (phi (.a, .b) m) (phi (.c, .a) m) = phi (.b, .c) m ∧
    V4.mul (phi (.c, .c) m) (phi (.b, .b) m) = phi (.a, .a) m := by
  constructor
  · rw [← phi_hom]; rfl
  · rw [← phi_hom]; rfl

-- Well-foundedness anchor: indices live in well-founded (ℕ, <), free of descending ∈-chains.
theorem index_well_founded : WellFounded (fun a b : Nat => a < b) :=
  Nat.lt_wfRel.wf

end NFAT.ThueMorse