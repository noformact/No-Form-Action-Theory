/-
  NFAT/Groups.lean
  Formalization of Chapters 3.8–3.9:
    - Theorem III.4: V₄ ≅ ℤ₂ × ℤ₂ and uniqueness among involutive order-4 groups (excluding C₄)
    - Theorem III.5: S₃ ≅ Aut(V₄) and transitivity + transposition forcing full S₃
    - Theorem III.6: H¹(S₃, V₄) = 0, H²(S₃, V₄) = 0, and V₄ ⋊ S₃ ≅ Sym(V₄) ≅ S₄
    - Remark III.17(2): Non-faithful V₄ ⋊_sgn S₃ contains an element of order 6, hence ≇ S₄
-/

namespace NFAT.Groups

-- =============================================================================
-- 1. Klein four-group V₄ = {e, a (M), b (D), c (I)} ≅ ℤ₂ × ℤ₂
-- =============================================================================

inductive V4 where
  | e  -- (0,0) Pure No Form / identity
  | a  -- (0,1) Manifestation M
  | b  -- (1,0) Motive Force D
  | c  -- (1,1) Isolation I
  deriving DecidableEq, Repr, BEq

namespace V4

def mul : V4 → V4 → V4
  | .e, x  => x
  | x,  .e => x
  | .a, .a => .e
  | .b, .b => .e
  | .c, .c => .e
  | .a, .b => .c
  | .b, .a => .c
  | .b, .c => .a
  | .c, .b => .a
  | .c, .a => .b
  | .a, .c => .b

def toZ2Pair : V4 → Bool × Bool
  | .e => (false, false)
  | .a => (false, true)
  | .b => (true, false)
  | .c => (true, true)

def ofZ2Pair : Bool × Bool → V4
  | (false, false) => .e
  | (false, true)  => .a
  | (true, false)  => .b
  | (true, true)   => .c

theorem one_mul (x : V4) : mul .e x = x := by cases x <;> rfl
theorem mul_one (x : V4) : mul x .e = x := by cases x <;> rfl
theorem mul_self (x : V4) : mul x x = .e := by cases x <;> rfl
theorem mul_comm (x y : V4) : mul x y = mul y x := by cases x <;> cases y <;> rfl
theorem mul_assoc (x y z : V4) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem ofZ2Pair_toZ2Pair (x : V4) : ofZ2Pair (toZ2Pair x) = x := by cases x <;> rfl
theorem toZ2Pair_ofZ2Pair (p : Bool × Bool) : toZ2Pair (ofZ2Pair p) = p := by
  rcases p with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> rfl

theorem toZ2Pair_hom (x y : V4) :
    toZ2Pair (mul x y) = (xor (toZ2Pair x).1 (toZ2Pair y).1, xor (toZ2Pair x).2 (toZ2Pair y).2) := by
  cases x <;> cases y <;> rfl

theorem third_unique (u v w : V4)
    (hu : u ≠ .e) (hv : v ≠ .e) (hw : w ≠ .e)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    w = mul u v := by
  cases u <;> cases v <;> cases w <;>
    first
    | rfl
    | exact absurd rfl hu
    | exact absurd rfl hv
    | exact absurd rfl hw
    | exact absurd rfl huv
    | exact absurd rfl huw
    | exact absurd rfl hvw

end V4

-- Theorem III.4: Any involutive group structure on {e, a, b, c} coincides strictly with V₄.
theorem v4_unique_involutive_group
    (op : V4 → V4 → V4)
    (h_assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (h_id_l  : ∀ x, op .e x = x)
    (h_id_r  : ∀ x, op x .e = x)
    (h_inv   : ∀ x, op x x = .e) :
    ∀ x y, op x y = V4.mul x y := by
  have cancel_l : ∀ u v w, op u v = op u w → v = w := by
    intro u v w h
    have h1 : op u (op u v) = op u (op u w) := by rw [h]
    rw [← h_assoc, ← h_assoc, h_inv, h_id_l, h_id_l] at h1
    exact h1
  have cancel_r : ∀ u v w, op v u = op w u → v = w := by
    intro u v w h
    have h1 : op (op v u) u = op (op w u) u := by rw [h]
    rw [h_assoc, h_assoc, h_inv, h_id_r, h_id_r] at h1
    exact h1
  intro x y
  cases x <;> cases y
  · exact h_id_l .e
  · exact h_id_l .a
  · exact h_id_l .b
  · exact h_id_l .c
  · exact h_id_r .a
  · exact h_inv .a
  · cases h : op .a .b
    · have := cancel_l .a .b .a (by rw [h, h_inv]); cases this
    · have := cancel_l .a .b .e (by rw [h, h_id_r]); cases this
    · have := cancel_r .b .a .e (by rw [h, h_id_l]); cases this
    · rfl
  · cases h : op .a .c
    · have := cancel_l .a .c .a (by rw [h, h_inv]); cases this
    · have := cancel_l .a .c .e (by rw [h, h_id_r]); cases this
    · rfl
    · have := cancel_r .c .a .e (by rw [h, h_id_l]); cases this
  · exact h_id_r .b
  · cases h : op .b .a
    · have := cancel_l .b .a .b (by rw [h, h_inv]); cases this
    · have := cancel_r .a .b .e (by rw [h, h_id_l]); cases this
    · have := cancel_l .b .a .e (by rw [h, h_id_r]); cases this
    · rfl
  · exact h_inv .b
  · cases h : op .b .c
    · have := cancel_l .b .c .b (by rw [h, h_inv]); cases this
    · rfl
    · have := cancel_l .b .c .e (by rw [h, h_id_r]); cases this
    · have := cancel_r .c .b .e (by rw [h, h_id_l]); cases this
  · exact h_id_r .c
  · cases h : op .c .a
    · have := cancel_l .c .a .c (by rw [h, h_inv]); cases this
    · have := cancel_r .a .c .e (by rw [h, h_id_l]); cases this
    · rfl
    · have := cancel_l .c .a .e (by rw [h, h_id_r]); cases this
  · cases h : op .c .b
    · have := cancel_l .c .b .c (by rw [h, h_inv]); cases this
    · rfl
    · have := cancel_r .b .c .e (by rw [h, h_id_l]); cases this
    · have := cancel_l .c .b .e (by rw [h, h_id_r]); cases this
  · exact h_inv .c

-- Explicit exclusion of C₄ (element 1 fails involutive self-cancellation 1 + 1 = 0).
theorem c4_not_involutive : ((1 : Nat) + 1) % 4 ≠ 0 := by decide

-- =============================================================================
-- 2. Automorphism group S₃ ≅ Aut(V₄) (Theorem III.3 & Theorem III.5)
-- =============================================================================

inductive S3 where
  | id  -- (a,b,c) ↦ (a,b,c)
  | r1  -- (a,b,c) ↦ (b,c,a)
  | r2  -- (a,b,c) ↦ (c,a,b)
  | ta  -- (a,b,c) ↦ (a,c,b)  fixes a, swaps b ↔ c
  | tb  -- (a,b,c) ↦ (c,b,a)  fixes b, swaps a ↔ c
  | tc  -- (a,b,c) ↦ (b,a,c)  fixes c, swaps a ↔ b
  deriving DecidableEq, Repr, BEq

namespace S3

def act : S3 → V4 → V4
  | .id, v  => v
  | _,   .e => .e
  | .r1, .a => .b
  | .r1, .b => .c
  | .r1, .c => .a
  | .r2, .a => .c
  | .r2, .b => .a
  | .r2, .c => .b
  | .ta, .a => .a
  | .ta, .b => .c
  | .ta, .c => .b
  | .tb, .a => .c
  | .tb, .b => .b
  | .tb, .c => .a
  | .tc, .a => .b
  | .tc, .b => .a
  | .tc, .c => .c

def mul : S3 → S3 → S3
  | .id, x   => x
  | x,   .id => x
  | .r1, .r1 => .r2
  | .r1, .r2 => .id
  | .r2, .r1 => .id
  | .r2, .r2 => .r1
  | .r1, .ta => .tc
  | .r1, .tb => .ta
  | .r1, .tc => .tb
  | .r2, .ta => .tb
  | .r2, .tb => .tc
  | .r2, .tc => .ta
  | .ta, .r1 => .tb
  | .ta, .r2 => .tc
  | .tb, .r1 => .tc
  | .tb, .r2 => .ta
  | .tc, .r1 => .ta
  | .tc, .r2 => .tb
  | .ta, .ta => .id
  | .tb, .tb => .id
  | .tc, .tc => .id
  | .ta, .tb => .r1
  | .ta, .tc => .r2
  | .tb, .ta => .r2
  | .tb, .tc => .r1
  | .tc, .ta => .r1
  | .tc, .tb => .r2

def inv : S3 → S3
  | .id => .id
  | .r1 => .r2
  | .r2 => .r1
  | .ta => .ta
  | .tb => .tb
  | .tc => .tc

def isOdd : S3 → Bool
  | .ta | .tb | .tc => true
  | _               => false

theorem mul_id_left (x : S3) : mul .id x = x := by cases x <;> rfl
theorem mul_id_right (x : S3) : mul x .id = x := by cases x <;> rfl
theorem mul_inv_left (x : S3) : mul (inv x) x = .id := by cases x <;> rfl
theorem mul_inv_right (x : S3) : mul x (inv x) = .id := by cases x <;> rfl
theorem mul_assoc (x y z : S3) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem act_id (v : V4) : act .id v = v := by cases v <;> rfl
theorem act_e (s : S3) : act s .e = .e := by cases s <;> rfl
theorem act_mul (s1 s2 : S3) (v : V4) : act (mul s1 s2) v = act s1 (act s2 v) := by
  cases s1 <;> cases s2 <;> cases v <;> rfl
theorem act_hom (s : S3) (v1 v2 : V4) : act s (V4.mul v1 v2) = V4.mul (act s v1) (act s v2) := by
  cases s <;> cases v1 <;> cases v2 <;> rfl

theorem act_faithful (s1 s2 : S3) (h : ∀ v, act s1 v = act s2 v) : s1 = s2 := by
  have ha := h .a
  have hb := h .b
  cases s1 <;> cases s2 <;> cases ha <;> cases hb <;> rfl

end S3

structure V4Aut where
  toFun   : V4 → V4
  map_e   : toFun .e = .e
  map_mul : ∀ x y, toFun (V4.mul x y) = V4.mul (toFun x) (toFun y)
  inj     : ∀ x y, toFun x = toFun y → x = y

-- S₃ ≅ Aut(V₄) (bijective group homomorphism)
def s3ToAut (s : S3) : V4Aut where
  toFun   := S3.act s
  map_e   := S3.act_e s
  map_mul := S3.act_hom s
  inj     := fun x y h => by
    have := congrArg (S3.act (S3.inv s)) h
    rw [← S3.act_mul, ← S3.act_mul, S3.mul_inv_left, S3.act_id, S3.act_id] at this
    exact this

theorem s3_aut_surj (f : V4Aut) : ∃ s : S3, ∀ v, S3.act s v = f.toFun v := by
  have ha_ne : f.toFun .a ≠ .e := fun h => by
    have := f.inj .a .e (by rw [h, f.map_e]); cases this
  have hb_ne : f.toFun .b ≠ .e := fun h => by
    have := f.inj .b .e (by rw [h, f.map_e]); cases this
  have hab_ne : f.toFun .a ≠ f.toFun .b := fun h => by
    have := f.inj .a .b h; cases this
  cases ha : f.toFun .a <;> cases hb : f.toFun .b
  · exact absurd ha ha_ne
  · exact absurd ha ha_ne
  · exact absurd ha ha_ne
  · exact absurd ha ha_ne
  · exact absurd hb hb_ne
  · exact absurd (ha.trans hb.symm) hab_ne
  · refine ⟨.id, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · refine ⟨.ta, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · exact absurd hb hb_ne
  · refine ⟨.tc, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · exact absurd (ha.trans hb.symm) hab_ne
  · refine ⟨.r1, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · exact absurd hb hb_ne
  · refine ⟨.r2, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · refine ⟨.tb, fun v => ?_⟩; cases v
    · exact f.map_e.symm
    · exact ha.symm
    · exact hb.symm
    · have hc := f.map_mul .a .b; rw [ha, hb] at hc; exact hc.symm
  · exact absurd (ha.trans hb.symm) hab_ne

-- Theorem III.5: Any subgroup of S₃ transitive on {a,b,c} containing a transposition is all of S₃.
structure S3Subgroup where
  mem        : S3 → Bool
  has_id     : mem .id = true
  closed_mul : ∀ x y, mem x = true → mem y = true → mem (S3.mul x y) = true

theorem s3_subgroup_uniqueness (H : S3Subgroup)
    (h_trans : ∀ x y : V4, x ≠ .e → y ≠ .e → ∃ s : S3, H.mem s = true ∧ S3.act s x = y)
    (h_transp : H.mem .ta = true ∨ H.mem .tb = true ∨ H.mem .tc = true) :
    ∀ s : S3, H.mem s = true := by
  have ⟨s1, hs1, hact1⟩ := h_trans .a .b (by decide) (by decide)
  have ⟨s2, hs2, hact2⟩ := h_trans .a .c (by decide) (by decide)
  have hr : H.mem .r1 = true ∧ H.mem .r2 = true := by
    cases s1
    · cases hact1
    · exact ⟨hs1, H.closed_mul .r1 .r1 hs1 hs1⟩
    · cases hact1
    · cases hact1
    · cases hact1
    · cases s2
      · cases hact2
      · cases hact2
      · exact ⟨H.closed_mul .r2 .r2 hs2 hs2, hs2⟩
      · cases hact2
      · exact ⟨H.closed_mul .tb .tc hs2 hs1, H.closed_mul .tc .tb hs1 hs2⟩
      · cases hact2
  have ⟨hr1, hr2⟩ := hr
  have ht : H.mem .ta = true ∧ H.mem .tb = true ∧ H.mem .tc = true := by
    rcases h_transp with hta | htb | htc
    · exact ⟨hta, H.closed_mul .r2 .ta hr2 hta, H.closed_mul .r1 .ta hr1 hta⟩
    · exact ⟨H.closed_mul .r1 .tb hr1 htb, htb, H.closed_mul .r2 .tb hr2 htb⟩
    · exact ⟨H.closed_mul .r2 .tc hr2 htc, H.closed_mul .r1 .tc hr1 htc, htc⟩
  intro s
  cases s
  · exact H.has_id
  · exact hr1
  · exact hr2
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

-- =============================================================================
-- 3. Semidirect product S₄ := V₄ ⋊ S₃ (Theorem III.6)
-- =============================================================================

structure S4 where
  v : V4
  s : S3
  deriving DecidableEq, Repr, BEq

namespace S4

def one : S4 := ⟨.e, .id⟩

def mul (p q : S4) : S4 :=
  ⟨V4.mul p.v (S3.act p.s q.v), S3.mul p.s q.s⟩

def inv (p : S4) : S4 :=
  ⟨S3.act (S3.inv p.s) p.v, S3.inv p.s⟩

def pow (p : S4) : Nat → S4
  | 0     => one
  | n + 1 => mul p (pow p n)

theorem one_mul (p : S4) : mul one p = p := by
  cases p with | mk v s =>
  simp only [one, mul, S3.act_id, V4.one_mul, S3.mul_id_left]

theorem mul_one (p : S4) : mul p one = p := by
  cases p with | mk v s =>
  simp only [one, mul, S3.act_e, V4.mul_one, S3.mul_id_right]

theorem mul_assoc (p q r : S4) : mul (mul p q) r = mul p (mul q r) := by
  cases p with | mk v1 s1 =>
  cases q with | mk v2 s2 =>
  cases r with | mk v3 s3 =>
  simp only [mul, S3.act_mul, S3.act_hom, V4.mul_assoc, S3.mul_assoc]

theorem mul_inv_left (p : S4) : mul (inv p) p = one := by
  cases p with | mk v s =>
  simp only [inv, mul, one, S3.mul_inv_left, V4.mul_self]

theorem mul_inv_right (p : S4) : mul p (inv p) = one := by
  cases p with | mk v s =>
  simp only [inv, mul, one, ← S3.act_mul, S3.mul_inv_right, S3.act_id, V4.mul_self]

-- Element orders in S₄ lie in {1, 2, 3, 4}: every element satisfies p⁴ = 1 ∨ p³ = 1.
theorem pow4_or_pow3_eq_one (p : S4) : pow p 4 = one ∨ pow p 3 = one := by
  cases p with | mk v s =>
  cases v <;> cases s <;> decide

end S4

-- =============================================================================
-- 4. Direct elementary proofs of H¹(S₃, V₄) = 0 and H²(S₃, V₄) = 0 (Theorem III.6)
-- =============================================================================

-- H¹(S₃, V₄) = 0: every 1-cocycle (crossed homomorphism) is a 1-coboundary.
theorem h1_s3_v4_vanishing (d : S3 → V4)
    (hd : ∀ g h, d (S3.mul g h) = V4.mul (d g) (S3.act g (d h))) :
    ∃ v : V4, ∀ g, d g = V4.mul v (S3.act g v) := by
  have hd_id : d .id = .e := by
    have h := hd .id .id
    rw [S3.mul_id_left, S3.act_id, V4.mul_self] at h
    exact h
  have hta_fix : d .ta = .e ∨ d .ta = .a := by
    have h := hd .ta .ta
    have hm : S3.mul .ta .ta = .id := rfl
    rw [hm, hd_id] at h
    cases ht : d .ta
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [ht] at h; cases h
    · rw [ht] at h; cases h
  have htb_fix : d .tb = .e ∨ d .tb = .b := by
    have h := hd .tb .tb
    have hm : S3.mul .tb .tb = .id := rfl
    rw [hm, hd_id] at h
    cases ht : d .tb
    · exact Or.inl rfl
    · rw [ht] at h; cases h
    · exact Or.inr rfl
    · rw [ht] at h; cases h
  have hr1 : d .r1 = V4.mul (d .ta) (S3.act .ta (d .tb)) := hd .ta .tb
  have hr2 : d .r2 = V4.mul (d .r1) (S3.act .r1 (d .r1)) := hd .r1 .r1
  have htc : d .tc = V4.mul (d .r1) (S3.act .r1 (d .ta)) := hd .r1 .ta
  rcases hta_fix with hta | hta <;> rcases htb_fix with htb | htb
  · refine ⟨.e, fun g => ?_⟩
    rw [hta, htb] at hr1; rw [hr1] at hr2; rw [hr1, hta] at htc
    cases g <;> simp only [hd_id, hta, htb, hr1, hr2, htc] <;> rfl
  · refine ⟨.a, fun g => ?_⟩
    rw [hta, htb] at hr1; rw [hr1] at hr2; rw [hr1, hta] at htc
    cases g <;> simp only [hd_id, hta, htb, hr1, hr2, htc] <;> rfl
  · refine ⟨.b, fun g => ?_⟩
    rw [hta, htb] at hr1; rw [hr1] at hr2; rw [hr1, hta] at htc
    cases g <;> simp only [hd_id, hta, htb, hr1, hr2, htc] <;> rfl
  · refine ⟨.c, fun g => ?_⟩
    rw [hta, htb] at hr1; rw [hr1] at hr2; rw [hr1, hta] at htc
    cases g <;> simp only [hd_id, hta, htb, hr1, hr2, htc] <;> rfl

-- H²(S₃, V₄) = 0: every normalized 2-cocycle splits, yielding an explicit isomorphism with S₄.
theorem h2_s3_v4_vanishing (f : S3 → S3 → V4)
    (hf_l : ∀ g, f .id g = .e)
    (hf_r : ∀ g, f g .id = .e)
    (hcoc : ∀ g h k, V4.mul (S3.act g (f h k)) (f g (S3.mul h k)) = V4.mul (f g h) (f (S3.mul g h) k)) :
    ∃ b : S3 → V4, ∀ g h, f g h = V4.mul (V4.mul (b g) (S3.act g (b h))) (b (S3.mul g h)) := by
  let twMul (p q : V4 × S3) : V4 × S3 :=
    (V4.mul (V4.mul p.1 (S3.act p.2 q.1)) (f p.2 q.2), S3.mul p.2 q.2)
  have h1l : ∀ p, twMul (.e, .id) p = p := fun ⟨v, g⟩ => by
    simp only [twMul, S3.act_id, V4.one_mul, hf_l, V4.mul_one, S3.mul_id_left]
  have h1r : ∀ p, twMul p (.e, .id) = p := fun ⟨v, g⟩ => by
    simp only [twMul, S3.act_e, V4.mul_one, hf_r, S3.mul_id_right]
  have hassoc : ∀ p q r, twMul (twMul p q) r = twMul p (twMul q r) := fun ⟨u, g⟩ ⟨v, h⟩ ⟨w, k⟩ => by
    simp only [twMul, S3.act_mul, S3.act_hom, S3.mul_assoc]
    congr 1
    simp only [V4.mul_assoc]
    rw [← V4.mul_assoc (f g h), V4.mul_comm (f g h), V4.mul_assoc (S3.act g (S3.act h w)), ← hcoc g h k]
  have hfta : f .ta .ta = .e ∨ f .ta .ta = .a := by
    have h := hcoc .ta .ta .ta
    have hm : S3.mul .ta .ta = .id := rfl
    rw [hm, hf_r, hf_l, V4.mul_one, V4.mul_one] at h
    cases ht : f .ta .ta
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [ht] at h; cases h
    · rw [ht] at h; cases h
  have hftb : f .tb .tb = .e ∨ f .tb .tb = .b := by
    have h := hcoc .tb .tb .tb
    have hm : S3.mul .tb .tb = .id := rfl
    rw [hm, hf_r, hf_l, V4.mul_one, V4.mul_one] at h
    cases ht : f .tb .tb
    · exact Or.inl rfl
    · rw [ht] at h; cases h
    · exact Or.inr rfl
    · rw [ht] at h; cases h
  let x : V4 := if f .ta .ta == .a then .b else .e
  let y : V4 := if f .tb .tb == .b then .a else .e
  let sa : V4 × S3 := (x, .ta)
  let sb : V4 × S3 := (y, .tb)
  have hsa2 : twMul sa sa = (.e, .id) := by
    rcases hfta with h | h
    · simp only [sa, x, twMul, h]; rfl
    · simp only [sa, x, twMul, h]; rfl
  have hsb2 : twMul sb sb = (.e, .id) := by
    rcases hftb with h | h
    · simp only [sb, y, twMul, h]; rfl
    · simp only [sb, y, twMul, h]; rfl
  let r  : V4 × S3 := twMul sa sb
  let r2 : V4 × S3 := twMul r r
  let sc : V4 × S3 := twMul r sa
  have hr_snd  : r.2 = .r1 := rfl
  have hr3_snd : (twMul r2 r).2 = .id := rfl
  have hr3 : twMul r2 r = (.e, .id) := by
    have hcomm : twMul r (twMul r2 r) = twMul (twMul r2 r) r := by
      have : twMul r (twMul r2 r) = twMul (twMul r r) (twMul r r) := by
        show twMul r (twMul (twMul r r) r) = twMul (twMul r r) (twMul r r)
        rw [hassoc r r r, ← hassoc r r (twMul r r)]
      rw [this]
      show twMul (twMul r r) (twMul r r) = twMul (twMul (twMul r r) r) r
      rw [← hassoc (twMul r r) r r]
    have hfst := congrArg Prod.fst hcomm
    change V4.mul (V4.mul r.1 (S3.act r.2 (twMul r2 r).1)) (f r.2 (twMul r2 r).2) =
           V4.mul (V4.mul (twMul r2 r).1 (S3.act (twMul r2 r).2 r.1)) (f (twMul r2 r).2 r.2) at hfst
    rw [hr_snd, hr3_snd, hf_r, hf_l, V4.mul_one, V4.mul_one, S3.act_id] at hfst
    have hfix : S3.act .r1 (twMul r2 r).1 = (twMul r2 r).1 := by
      rw [V4.mul_comm (twMul r2 r).1 r.1] at hfst
      have := congrArg (V4.mul r.1) hfst
      rw [← V4.mul_assoc r.1 r.1, ← V4.mul_assoc r.1 r.1, V4.mul_self r.1, V4.one_mul, V4.one_mul] at this
      exact this
    have he : (twMul r2 r).1 = .e := by
      cases hv : (twMul r2 r).1
      · rfl
      · rw [hv] at hfix; cases hfix
      · rw [hv] at hfix; cases hfix
      · rw [hv] at hfix; cases hfix
    exact Prod.ext he hr3_snd
  have hrr2 : twMul r r2 = (.e, .id) := by
    show twMul r (twMul r r) = (.e, .id)
    rw [← hassoc]; exact hr3
  have hsba : twMul sb sa = r2 := by
    have h1 : twMul (twMul sb sa) r = (.e, .id) := by
      show twMul (twMul sb sa) (twMul sa sb) = (.e, .id)
      rw [hassoc, ← hassoc sa sa sb, hsa2, h1l, hsb2]
    have h2 := congrArg (fun z => twMul z r2) h1
    rw [hassoc, hrr2, h1r, h1l] at h2
    exact h2
  have hrsb : twMul r sb = sa := by
    show twMul (twMul sa sb) sb = sa
    rw [hassoc, hsb2, h1r]
  have hsar : twMul sa r = sb := by
    show twMul sa (twMul sa sb) = sb
    rw [← hassoc, hsa2, h1l]
  have hr2sa : twMul r2 sa = sb := by
    rw [← hsba, hassoc, hsa2, h1r]
  have hr2r2 : twMul r2 r2 = r := by
    show twMul (twMul r r) (twMul r r) = r
    rw [hassoc, ← hassoc r r r, hr3, h1r]
  have hsbr : twMul sb r = sc := by
    show twMul sb (twMul sa sb) = twMul r sa
    rw [← hassoc, hsba]
    show twMul (twMul r r) sb = twMul r sa
    rw [hassoc, hrsb]
  have hsar2 : twMul sa r2 = sc := by
    show twMul sa (twMul r r) = sc
    rw [← hassoc, hsar, hsbr]
  have hr2sb : twMul r2 sb = sc := by
    show twMul (twMul r r) sb = twMul r sa
    rw [hassoc, hrsb]
  have hsbr2 : twMul sb r2 = sa := by
    show twMul sb (twMul r r) = sa
    rw [← hassoc, hsbr]
    show twMul (twMul r sa) r = sa
    rw [hassoc, hsar, hrsb]
  have h_rsc : twMul r sc = sb := by
    show twMul r (twMul r sa) = sb
    rw [← hassoc]; exact hr2sa
  have h_r2sc : twMul r2 sc = sa := by
    show twMul r2 (twMul r sa) = sa
    rw [← hassoc, hr3, h1l]
  have h_sasc : twMul sa sc = r2 := by
    show twMul sa (twMul r sa) = r2
    rw [← hassoc, hsar, hsba]
  have h_sbsc : twMul sb sc = r := by
    show twMul sb (twMul r sa) = r
    rw [← hassoc, hsbr]
    show twMul (twMul r sa) sa = r
    rw [hassoc, hsa2, h1r]
  have h_scr : twMul sc r = sa := by
    show twMul (twMul r sa) r = sa
    rw [hassoc, hsar, hrsb]
  have h_scr2 : twMul sc r2 = sb := by
    show twMul (twMul r sa) r2 = sb
    rw [hassoc, hsar2, h_rsc]
  have h_scsa : twMul sc sa = r := by
    show twMul (twMul r sa) sa = r
    rw [hassoc, hsa2, h1r]
  have h_scsb : twMul sc sb = r2 := by
    show twMul (twMul r sa) sb = r2
    rw [hassoc]
  have h_scsc : twMul sc sc = (.e, .id) := by
    show twMul (twMul r sa) (twMul r sa) = (.e, .id)
    rw [hassoc, ← hassoc sa r sa, hsar, hsba, hrr2]
  let s : S3 → V4 × S3
    | .id => (.e, .id)
    | .r1 => r
    | .r2 => r2
    | .ta => sa
    | .tb => sb
    | .tc => sc
  have hs_snd : ∀ g, (s g).2 = g := fun g => by cases g <;> rfl
  have hs_hom : ∀ g h, twMul (s g) (s h) = s (S3.mul g h) := by
    intro g h
    cases g <;> cases h
    · exact h1l _
    · exact h1l _
    · exact h1l _
    · exact h1l _
    · exact h1l _
    · exact h1l _
    · exact h1r _
    · rfl
    · exact hrr2
    · rfl
    · exact hrsb
    · exact h_rsc
    · exact h1r _
    · exact hr3
    · exact hr2r2
    · exact hr2sa
    · exact hr2sb
    · exact h_r2sc
    · exact h1r _
    · exact hsar
    · exact hsar2
    · exact hsa2
    · rfl
    · exact h_sasc
    · exact h1r _
    · exact hsbr
    · exact hsbr2
    · exact hsba
    · exact hsb2
    · exact h_sbsc
    · exact h1r _
    · exact h_scr
    · exact h_scr2
    · exact h_scsa
    · exact h_scsb
    · exact h_scsc
  refine ⟨fun g => (s g).1, fun g h => ?_⟩
  have hfst := congrArg Prod.fst (hs_hom g h)
  simp only [twMul, hs_snd] at hfst
  have := congrArg (V4.mul (V4.mul (s g).1 (S3.act g (s h).1))) hfst
  rw [← V4.mul_assoc, V4.mul_self, V4.one_mul] at this
  exact this

-- =============================================================================
-- 5. Holomorph isomorphism S₄ = V₄ ⋊ S₃ ≅ Sym(V₄) (Step 3 of Theorem III.6)
-- =============================================================================

structure Perm4 where
  toFun     : V4 → V4
  invFun    : V4 → V4
  left_inv  : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

def Perm4.comp (f g : Perm4) : Perm4 where
  toFun     := fun x => f.toFun (g.toFun x)
  invFun    := fun x => g.invFun (f.invFun x)
  left_inv  := fun x => by rw [f.left_inv, g.left_inv]
  right_inv := fun x => by rw [g.right_inv, f.right_inv]

def s4ToPerm (p : S4) : Perm4 where
  toFun     := fun x => V4.mul p.v (S3.act p.s x)
  invFun    := fun x => S3.act (S3.inv p.s) (V4.mul p.v x)
  left_inv  := fun x => by
    rw [← V4.mul_assoc, V4.mul_self, V4.one_mul, ← S3.act_mul, S3.mul_inv_left, S3.act_id]
  right_inv := fun x => by
    rw [← S3.act_mul, S3.mul_inv_right, S3.act_id, ← V4.mul_assoc, V4.mul_self, V4.one_mul]

theorem s4ToPerm_hom (p q : S4) (x : V4) :
    (s4ToPerm (S4.mul p q)).toFun x = (Perm4.comp (s4ToPerm p) (s4ToPerm q)).toFun x := by
  simp only [s4ToPerm, Perm4.comp, S4.mul, S3.act_mul, S3.act_hom, V4.mul_assoc]

theorem s4ToPerm_inj (p q : S4) (h : ∀ x, (s4ToPerm p).toFun x = (s4ToPerm q).toFun x) : p = q := by
  have hv : p.v = q.v := by
    have h0 := h .e
    simp only [s4ToPerm, S3.act_e, V4.mul_one] at h0
    exact h0
  have hs : p.s = q.s := S3.act_faithful p.s q.s fun x => by
    have hx := h x
    simp only [s4ToPerm, hv] at hx
    have := congrArg (V4.mul q.v) hx
    rw [← V4.mul_assoc, ← V4.mul_assoc, V4.mul_self, V4.one_mul, V4.one_mul] at this
    exact this
  cases p; cases q; cases hv; cases hs; rfl

theorem s4ToPerm_surj (π : Perm4) : ∃ p : S4, ∀ x, (s4ToPerm p).toFun x = π.toFun x := by
  let v := π.toFun .e
  let gFun : V4 → V4 := fun x => V4.mul v (π.toFun x)
  have hge : gFun .e = .e := V4.mul_self v
  have hginj : ∀ x y, gFun x = gFun y → x = y := fun x y h => by
    have h1 := congrArg (V4.mul v) h
    simp only [gFun, ← V4.mul_assoc, V4.mul_self, V4.one_mul] at h1
    have h2 := congrArg π.invFun h1
    rw [π.left_inv, π.left_inv] at h2
    exact h2
  have hgne : ∀ x, x ≠ .e → gFun x ≠ .e := fun x hx h => hx (hginj x .e (by rw [h, hge]))
  have hgmul : ∀ x y, gFun (V4.mul x y) = V4.mul (gFun x) (gFun y) := by
    intro x y
    by_cases hx : x = .e
    · subst hx; rw [V4.one_mul, hge, V4.one_mul]
    · by_cases hy : y = .e
      · subst hy; rw [V4.mul_one, hge, V4.mul_one]
      · by_cases hxy : x = y
        · subst hxy; rw [V4.mul_self, hge, V4.mul_self]
        · have hz_ne : V4.mul x y ≠ .e := fun h => by
            have := congrArg (V4.mul x) h
            rw [← V4.mul_assoc, V4.mul_self, V4.one_mul, V4.mul_one] at this
            exact hxy this.symm
          have hzx : V4.mul x y ≠ x := fun h => by
            have := congrArg (V4.mul x) h
            rw [← V4.mul_assoc, V4.mul_self, V4.one_mul] at this
            exact hy this
          have hzy : V4.mul x y ≠ y := fun h => by
            have := congrArg (fun t => V4.mul t y) h
            rw [V4.mul_assoc, V4.mul_self, V4.mul_one] at this
            exact hx this
          exact V4.third_unique (gFun x) (gFun y) (gFun (V4.mul x y))
            (hgne x hx) (hgne y hy) (hgne _ hz_ne)
            (fun h => hxy (hginj _ _ h))
            (fun h => hzx (hginj _ _ h.symm))
            (fun h => hzy (hginj _ _ h.symm))
  let gAut : V4Aut := ⟨gFun, hge, hgmul, hginj⟩
  obtain ⟨s, hs⟩ := s3_aut_surj gAut
  refine ⟨⟨v, s⟩, fun x => ?_⟩
  show V4.mul v (S3.act s x) = π.toFun x
  rw [hs x]
  simp only [gAut, gFun, ← V4.mul_assoc, V4.mul_self, V4.one_mul]

-- =============================================================================
-- 6. Remark III.17(2): Non-faithful V₄ ⋊_sgn S₃ contains order 6, hence ≇ S₄
-- =============================================================================

def actSgn (s : S3) (v : V4) : V4 :=
  if S3.isOdd s then S3.act .tc v else v  -- swaps a ↔ b, fixes c; C₃ acts trivially

def sgnMul (p q : V4 × S3) : V4 × S3 :=
  (V4.mul p.1 (actSgn p.2 q.1), S3.mul p.2 q.2)

def sgnPow (p : V4 × S3) : Nat → V4 × S3
  | 0     => (.e, .id)
  | n + 1 => sgnMul p (sgnPow p n)

theorem sgn_order_6_witness :
    sgnPow (.a, .r1) 2 ≠ (.e, .id) ∧
    sgnPow (.a, .r1) 3 ≠ (.e, .id) ∧
    sgnPow (.a, .r1) 4 ≠ (.e, .id) ∧
    sgnPow (.a, .r1) 6 = (.e, .id) := by
  decide

theorem sgnSemidirect_no_inj_hom_to_S4 :
    ¬ ∃ φ : V4 × S3 → S4,
        (∀ p q, φ (sgnMul p q) = S4.mul (φ p) (φ q)) ∧
        (∀ p q, φ p = φ q → p = q) ∧
        φ (.e, .id) = S4.one := by
  intro ⟨φ, hhom, hinj, hone⟩
  have hpow : ∀ p n, φ (sgnPow p n) = S4.pow (φ p) n := fun p n => by
    induction n with
    | zero => exact hone
    | succ k ih => simp only [sgnPow, S4.pow, hhom, ih]
  have h43 := S4.pow4_or_pow3_eq_one (φ (.a, .r1))
  rcases h43 with h4 | h3
  · rw [← hpow, ← hone] at h4
    exact sgn_order_6_witness.2.2.1 (hinj _ _ h4)
  · rw [← hpow, ← hone] at h3
    exact sgn_order_6_witness.2.1 (hinj _ _ h3)

-- Cayley double transpositions (Definition III.3)
def leftMulPerm (u : V4) : Perm4 where
  toFun     := V4.mul u
  invFun    := V4.mul u
  left_inv  := fun x => by rw [← V4.mul_assoc, V4.mul_self, V4.one_mul]
  right_inv := fun x => by rw [← V4.mul_assoc, V4.mul_self, V4.one_mul]

theorem def_III_3_double_transpositions :
    (leftMulPerm .a).toFun .e = .a ∧ (leftMulPerm .a).toFun .b = .c ∧
    (leftMulPerm .b).toFun .e = .b ∧ (leftMulPerm .b).toFun .a = .c ∧
    (leftMulPerm .c).toFun .e = .c ∧ (leftMulPerm .c).toFun .a = .b := by
  decide

end NFAT.Groups