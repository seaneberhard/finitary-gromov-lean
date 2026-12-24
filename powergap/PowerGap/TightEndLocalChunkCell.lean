/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndCoreTrace
public import PowerGap.TightEndLocalLadder
public import PowerGap.TightEndLocalProbes

/-! Initialization by a single record of deep commutators and termination by separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

theorem ProbeCost.start (pr : ProbeCost E p j ε δ)
    (ne : s.Nonempty) (u : relatives s R = C)
    (pos : 0 < N) (unit : f h 1)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f a₀ C h)^p, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) ε) :
    ∃ b, Shrink s b (N^j) ∧
      Centered (relatives b R) (localLevel f a₀ (relatives b R) h) δ := by
  obtain ⟨i₀,h₀⟩ := ne
  have ne : s.Nonempty := ⟨i₀,h₀⟩
  have one : 1 ∈ C := u ▸ rel_one (R := R) ne
  obtain ⟨b,c,t⟩ := pr.shrink (level_one one unit) ne (cut _ h₀) pos
  refine ⟨b,c,?_⟩
  intro W w X x
  obtain ⟨i,hi,k,hk,rfl⟩ := unpack x
  rw [show (R i)⁻¹*R k = ((R i₀)⁻¹*R i)⁻¹*((R i₀)⁻¹*R k) by group]
  exact t i hi k hk W (level_mono ((rel_sub c.1).trans u.subset) w)

omit [DecidableEq (Rot E)] in
theorem Tight.single (a : Tight b R ρ) (u : b ⊆ s)
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ρ < ud (R i) (R k)) : b.card ≤ 1 :=
  Finset.card_le_one.mpr fun i hi k hk => by_contra fun ne =>
    not_lt_of_ge (a i hi k hk) (sep _ (u hi) _ (u hk) ne)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The localization inequality. Exponential precision on the deepest level is charged only to the initial probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] {B : ℕ}

theorem ProbeCost.count (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k ≤ h, f k 1)
    (base : a₀ 0 = 1) (first : ∀ X ∈ C, f 0 X)
    (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f a₀ C h)^p, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) ε)
    (pay : AbelCost E δ ρ B)
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ρ < ud (R i) (R k)) :
    s.card ≤ N^j*(M^j)^h*B := by
  obtain ⟨a,small,old⟩ := pr.start ne eq np (unit _ le_rfl) cut
  obtain ⟨b,t,q⟩ := pr.descent mc mp pos len fit gap sh w next
    (fun i hi => unit i hi.le) small.2.1 ((rel_sub small.1).trans eq.subset) old le_rfl
  rw [Nat.sub_self] at q
  have p := small.trans t
  have sub : relatives b R ⊆ C := (rel_sub p.1).trans eq.subset
  have g : relatives b R ⊆ localLevel f a₀ (relatives b R) 0 := by
    intro U u
    exact mem_filter.mpr ⟨by rw [base,pow_one];exact u,first _ (sub u)⟩
  obtain ⟨z,v,hz⟩ := Centered.last t.2.1 (q.sub g) pay
  have last := p.trans v
  exact last.2.2.trans ((Nat.mul_le_mul_left _ (hz.single last.1 sep)).trans_eq (Nat.mul_one _))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Explicit margins for compressing an almost commuting family at inverse polynomial precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem local_size (big : 6000001 ≤ n) (size : n^(k+3) ≤ 2^l) :
    1+invPower n (k+2) ≤ 2^l*invPower n (k+2) := by
  have p := power_pos big (k+2)
  have le : 2*power n (k+2) ≤ 2^l :=
    (power_gain big (by omega : k+2 < k+3) (by norm_num)).trans (by
      unfold power
      exact_mod_cast size)
  apply (le_trans (show 1+invPower n (k+2) ≤ 2 by linarith only [invPower_one big (k+2)]))
  rw [invPower,← div_eq_mul_inv,le_div_iff₀ p]
  exact le

theorem local_price_fit (big : 6000001 ≤ n) (k : ℕ) :
    (n:ℝ)^2*((invPower n (2*k+6))⁻¹*(8*invPower n (4*k+30))) ≤
      invPower n (2*k+20) := by
  have z : (invPower n (2*k+6))⁻¹ = power n (2*k+6) := inv_inv _
  have d : (n:ℝ)^2 = power n 2 := by simp [power]
  rw [z,d,← mul_assoc,power_mul,mul_left_comm,← mul_assoc]
  exact power_inv_gain big (by omega) (by norm_num)

theorem local_price_room (big : 6000001 ≤ n) (k : ℕ) :
    (4*invPower n (k+2))^2+2*((n:ℝ)*invPower n (2*k+6)) ≤ (invPower n (k+1))^2 := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  rw [mul_pow,invPower_pow,invPower_pow,e]
  linarith only [invPower_gain big (by omega : (k+1)*2 < (k+2)*2)
    (by norm_num : (32:ℝ) ≤ 6000001),power_inv_gain big
      (by omega : 1+(k+1)*2 < 2*k+6) (by norm_num : (4:ℝ) ≤ 6000001)]

theorem local_price_reserve (big : 6000001 ≤ n) (k : ℕ) :
    invPower n (4*k+31)+6*(n:ℝ)*(invPower n (2*k+20))^2 ≤ invPower n (4*k+30) ∧
    invPower n (k+1)+8*(n:ℝ)*invPower n (2*k+20) ≤ invPower n k := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  rw [invPower_pow,e]
  constructor
  · linarith only [invPower_gain big (by omega : 4*k+30 < 4*k+31)
      (by norm_num : (2:ℝ) ≤ 6000001),power_inv_gain big
        (by omega : 1+(4*k+30) < (2*k+20)*2) (by norm_num : (12:ℝ) ≤ 6000001)]
  linarith only [invPower_gain big (by omega : k < k+1)
    (by norm_num : (2:ℝ) ≤ 6000001),power_inv_gain big
      (by omega : 1+k < 2*k+20) (by norm_num : (16:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Uniform cost estimates for powers of the dimension bound and a list of probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_power_size (big : 6000001 ≤ t) (dim : n ≤ (2^t)^13700000) (small : k ≤ 6130) :
    n^k ≤ 2^(t^3) := by
  refine (Nat.pow_le_pow_left dim k).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show t^3 = t*t^2 by ring]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 13700000 small).trans
    (le_trans (by decide : 13700000*6130 ≤ 6000001^2) (Nat.pow_le_pow_left big 2)))

theorem local_cost_gain (big : 6000001 ≤ t) (large : 6000001 ≤ n) (dim : n ≤ (2^t)^13700000) :
    (3/4:ℝ)^(t^4) ≤ invPower n 2020 := by
  have s : 3*t^3 ≤ t^4 := (Nat.mul_le_mul_right (t^3) (by omega : 3 ≤ t)).trans_eq
    (by ring)
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) s).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (by norm_num : (3/4:ℝ)^3 ≤ 2⁻¹) (t^3)).trans ?_
  rw [inv_pow,invPower,inv_le_inv₀ (by positivity) (power_pos large _)]
  unfold power
  exact_mod_cast local_power_size big dim (by decide : 2020 ≤ 6130)

theorem local_probe_size (big : 6000001 ≤ t) (dim : n ≤ (2^t)^13700000) :
    (n^6130)^(t^4) ≤ 2^(t^7) := by
  refine (Nat.pow_le_pow_left (local_power_size big dim le_rfl) (t^4)).trans_eq ?_
  rw [← pow_mul,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Bound all word lengths needed in the descent by a single small power of the probe length bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_span (big : 6000001 ≤ t) :
    16^(t^2)+2 ≤ 2^(t^7) := by
  have u := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 5)
  rw [pow_one] at u
  have e : 5*t^2 ≤ t^7 := (Nat.mul_le_mul_right (t^2) (show 5 ≤ t^5 by omega)).trans_eq
    (by rw [← pow_add])
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*t^2+1 ≤ t^7 by
    have := Nat.one_le_pow 2 t (by omega)
    omega)
  rw [pow_succ,pow_mul] at h
  have g : 2 ≤ 16^(t^2) := (by decide : 2 ≤ 16).trans
    (Nat.le_self_pow (by positivity : t^2 ≠ 0) 16)
  change 16^(t^2) * 2 ≤ 2^(t^7) at h
  omega

theorem local_reach (big : 6000001 ≤ t) (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7)) :
    8*r+2 ≤ 2^(t^8) ∧ 25*(r*(p*p))+8*r ≤ 2^(t^8) := by
  have u : 4*t^7 ≤ t^8 :=
    (Nat.mul_le_mul_right (t^7) (show 4 ≤ t by omega)).trans_eq (by ring)
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) u
  rw [mul_comm,pow_mul] at g
  set b := 2^(t^7)
  have a : 64 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by
    have := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) t
    omega : 6 ≤ t^7)
  have k := Nat.mul_le_mul x (Nat.mul_le_mul y y)
  have l : b ≤ b*(b*b) := Nat.le_mul_of_pos_right b (by positivity)
  have c := Nat.mul_le_mul_right (b*(b*b)) a
  rw [show b*(b*(b*b)) = b^4 by ring] at c
  constructor <;> omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Control the accumulated error of the commutator expansions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_accumulate (big : 6000001 ≤ t) (dim : n ≤ (2^t)^13700000)
    (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7)) :
    10*r*p^6*n^2591 ≤ 2^(t^8) := by
  have z := local_power_size big dim (by decide : 2591 ≤ 6130)
  have a : 10 ≤ 2^(t^7) := (by decide : 10 ≤ 2^4).trans
    (Nat.pow_le_pow_right (by decide) (by
      have := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) t
      omega : 4 ≤ t^7))
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a x) (Nat.pow_le_pow_left y 6))
    (z.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 7))))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 9*t^7 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (t^7) (show 9 ≤ t by omega)).trans_eq (by ring)

theorem local_meta_small (big : 6000001 ≤ t) (large : 6000001 ≤ n)
    (dim : n ≤ (2^t)^13700000) (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7))
    (q : η ≤ ((2:ℝ)^(t^8))⁻¹) : metaErr r (p*p) η ≤ invPower n 2591 := by
  have u : metaErr r (p*p) η = ((10*r*p^6:ℕ):ℝ)*η := by
    unfold metaErr
    push_cast
    ring
  rw [u]
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ ↑(10*r*p^6:ℕ))).trans ?_
  rw [← div_eq_mul_inv,invPower,← one_div,div_le_div_iff₀ (by positivity) (power_pos large _),
    one_mul]
  unfold power
  exact_mod_cast local_accumulate big dim x y

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Combine all supplementary almost commuting records into one charge proportional to dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_charge (big : 6000001 ≤ t) (d : ℕ) :
    (((2^(t^4*d))^(t^4) * 2^(t^4*d))^(t^4))^(t^2)*2^(t^4*d) ≤
    (2:ℕ)^(t^15*d) := by
  rw [← pow_mul,← pow_mul,← pow_add (2:ℕ),← pow_mul,← pow_add (2:ℕ)]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (t^14+t^10+t^4)*d := by ring
    _ ≤ t^15*d := by
      apply Nat.mul_le_mul_right
      have a := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 10 ≤ 14)
      have b := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 4 ≤ 14)
      have c := Nat.mul_le_mul_right (t^14) (show 3 ≤ t by omega)
      rw [show t*t^14 = t^15 by ring] at c
      omega

theorem local_step (i : ℕ) : 4*(16^i+2) ≤ 16^(i+1) := by
  have := Nat.one_le_pow i 16 (by decide)
  rw [pow_succ]
  omega

theorem local_ceil (big : 6000001 ≤ t) (e : i ≤ t^2) : 16^i+2 ≤ 2^(t^7) :=
  (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 16) e) 2).trans (local_span big)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The last displacement is exponentially small even after multiplication by a full list of probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_packet (len : p ≤ 2^(t^7)) (fine : k+t^7 ≤ 2^(t^2)) :
    (p:ℝ)*((2:ℝ)^(2^(t^2)+1))⁻¹+(p:ℝ)*((2:ℝ)^(2^(t^2)+1))⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (calc
    2*p*2^k ≤ 2*2^(t^7)*2^k := by gcongr
    _ = 2^(k+t^7+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right fine 1))

theorem local_bracket_length (big : 6000001 ≤ t) (x : p ≤ 2^(t^7)) (y : 1 ≤ p) :
    4*(16^(t^2)*p) ≤ 2^(t^8) := by
  have a := local_span big
  have b := (local_reach big (show 16^(t^2) ≤ 2^(t^7) by omega) x).2
  have c := Nat.mul_le_mul_left (16^(t^2)) (Nat.le_mul_of_pos_right p y)
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Each commutator recorded on the last list is already a short word in the fine displacement set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

variable {t : ℕ}

def nearby (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J)
    (C : Finset (Rot E)) (l : ℕ) (δ : ℝ) :=
  (C^l).filter fun X => Motion P b X δ

theorem Actions.nearby (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 6000001 ≤ t) (len : p ≤ 2^(t^7)) (pos : 1 ≤ p)
    (fine : k+t^7 ≤ 2^(t^2)) (u : U ∈ C)
    (w : W ∈ (localLevel (motionTest P b) (fun i => 16^i) C (t^2))^p) :
    ⁅U,W⁆ ∈ nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹ := by
  let Q := localLevel (motionTest P b) (fun i => 16^i) C (t^2)
  have a : Q ⊆ C^(16^(t^2)) := filter_subset _ _
  have y := word_charge a w
  have e := act.word (C := Q) (fun _ x => closed_word sub (a x))
    (b := b) (δ := ((2:ℝ)^(2^(t^2)+1))⁻¹) (fun _ x => (mem_filter.mp x).2) w
  refine mem_filter.mpr ⟨?_,(act.short (sub _ u) (closed_word sub y) e).mono
    (local_packet len fine)⟩
  have h : U ∈ C^1 := by simpa
  have x := pow_subset_pow_right one (show 1 ≤ 16^(t^2)*p from Nat.one_le_iff_ne_zero.mpr (by positivity)) h
  exact pow_subset_pow_right one (local_bracket_length big len pos) (bracket_charge sym x y)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Retain a record that distinguishes every pair of prefixes after multiplying on the right. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ} [DecidableEq J]

def PrefixGap (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (S : Finset (Rot E))
    (δ ρ : ℝ) :=
  ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∃ i ∈ b,
    δ < ud (P i U) (P i V) + 2*(b.card:ℝ)*ρ

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem ud.tail (U V X Y : Rot E) :
    ud U V ≤ ud X 1 + ud (U*X) (V*Y) + ud Y 1 := by
  have a : ud U (U*X) = ud X 1 := by
    rw [ud.symm]
    simpa using ud.left U X 1
  have b : ud (V*Y) V = ud Y 1 := by simpa using ud.left V Y 1
  rw [← a,← b,add_assoc]
  exact (ud.tri U (U*X) V).trans (add_le_add le_rfl (ud.tri (U*X) (V*Y) V))

omit [DecidableEq (Rot E)] in
theorem PrefixGap.shift (gap : PrefixGap P b S δ ρ) (act : Actions H P)
    (u : U ∈ S) (v : V ∈ S) (ne : U ≠ V) (hu : U ∈ H) (hv : V ∈ H)
    (hx : X ∈ H) (hy : Y ∈ H) (a : Motion P b X ρ) (d : Motion P b Y ρ)
    (free : i ∉ b) :
    ∃ j ∈ insert i b, δ < ud (P j (U*X)) (P j (V*Y)) + 2*((insert i b).card:ℝ)*ρ := by
  obtain ⟨j,z,g⟩ := gap U u V v ne
  refine ⟨j,mem_insert_of_mem z,?_⟩
  rw [act.mul j hu hx,act.mul j hv hy,card_insert_of_notMem free,Nat.cast_succ]
  linarith only [g,a _ z,d _ z,ud.tail (P j U) (P j V) (P j X) (P j Y)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! All choices on a newly marked block give distinct products, with the same bound on future losses. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ} [DecidableEq J]

theorem PrefixGap.append (gap : PrefixGap P b S δ ρ) (act : Actions H P)
    (hs : ∀ X ∈ S, X ∈ H) (ht : ∀ X ∈ T, X ∈ H)
    (tail : ∀ X ∈ T, Motion P b X ρ) (free : i ∉ b) (pos : 0 ≤ ρ)
    (sep : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y))
    (room : 2*((insert i b).card:ℝ)*ρ ≤ δ) :
    ∃ A ⊆ S*T, PrefixGap P (insert i b) A δ ρ ∧ A.card = S.card*T.card := by
  let f := fun z : Rot E × Rot E => z.1*z.2
  have test (z) (x : z ∈ S ×ˢ T) (w) (y : w ∈ S ×ˢ T) (e : z ≠ w) :
      ∃ j ∈ insert i b, δ < ud (P j (f z)) (P j (f w)) + 2*((insert i b).card:ℝ)*ρ := by
    obtain ⟨U,X⟩ := z
    obtain ⟨V,Y⟩ := w
    obtain ⟨u,a⟩ := mem_product.mp x
    obtain ⟨v,d⟩ := mem_product.mp y
    change U ∈ S at u
    change V ∈ S at v
    change X ∈ T at a
    change Y ∈ T at d
    by_cases q : U = V
    · subst V
      refine ⟨i,mem_insert_self _ _,?_⟩
      dsimp only [f]
      rw [act.mul i (hs _ u) (ht _ a),act.mul i (hs _ u) (ht _ d),ud.left]
      exact (sep _ a _ d (fun t => e (by rw [t]))).trans_le (le_add_of_nonneg_right
        (by positivity))
    exact gap.shift act u v q (hs _ u) (hs _ v) (ht _ a) (ht _ d) (tail _ a) (tail _ d) free
  refine ⟨(S ×ˢ T).image f,?_,?_,?_⟩
  · intro X x
    obtain ⟨z,h,rfl⟩ := mem_image.mp x
    exact mul_mem_mul (mem_product.mp h).1 (mem_product.mp h).2
  · intro U u V v e
    obtain ⟨z,h,rfl⟩ := mem_image.mp u
    obtain ⟨w,k,rfl⟩ := mem_image.mp v
    exact test _ h _ k (fun a => e (congrArg f a))
  rw [card_image_of_injOn,card_product]
  intro z x w y g
  by_contra e
  obtain ⟨j,_,a⟩ := test _ x _ y e
  rw [g,ud,sub_self,norm_zero,zero_add] at a
  exact a.not_ge room

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Mark as many blocks as possible and use maximality for every remaining projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ} [DecidableEq J]

def CanMark (P : ∀ i, Rot E → Rot (F' i)) (C : Finset (Rot E)) (l : ℕ)
    (δ ρ : ℝ) (N : ℕ) (b : Finset J) :=
  ∃ S ⊆ C^(l*b.card), PrefixGap P b S δ ρ ∧ N^b.card ≤ S.card

omit [DecidableEq J] in
theorem canMark_empty : CanMark P C l δ ρ N ∅ := by
  refine ⟨{1},by simp,?_,by simp⟩
  intro x hx y hy e
  exact (e ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

theorem mark_stop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (pos : 0 ≤ ρ)
    (room : 2*(c.card:ℝ)*ρ ≤ δ) (l N : ℕ) :
    ∃ b ⊆ c, CanMark P C l δ ρ N b ∧ ∀ i ∈ c, i ∉ b →
      ∀ T ⊆ nearby P b C l ρ,
        (∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y)) → T.card ≤ N := by
  let a := c.powerset.filter (CanMark P C l δ ρ N)
  have e : a.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),canMark_empty⟩⟩
  obtain ⟨b,h,t⟩ := exists_max_image a Finset.card e
  obtain ⟨u,g⟩ := mem_filter.mp h
  have d := mem_powerset.mp u
  refine ⟨b,d,g,?_⟩
  intro i hi free T w sep
  by_contra! bad
  obtain ⟨S,y,z,x⟩ := g
  have l₁ : T ⊆ C^l := w.trans (filter_subset _ _)
  have l₂ := insert_subset hi d
  have a₀ : 2*((insert i b).card:ℝ)*ρ ≤ δ := by
    refine le_trans ?_ room
    gcongr
  obtain ⟨A,r,p,o⟩ := z.append act (fun _ s => closed_word sub (y s))
    (fun _ s => closed_word sub (l₁ s)) (fun _ s => (mem_filter.mp (w s)).2) free pos sep a₀
  have new : insert i b ∈ a := by
    refine mem_filter.mpr ⟨mem_powerset.mpr l₂,A,?_,p,?_⟩
    · rw [card_insert_of_notMem free,Nat.mul_succ,pow_add]
      exact r.trans (mul_subset_mul y l₁)
    rw [card_insert_of_notMem free,pow_succ,o]
    exact Nat.mul_le_mul x bad.le
  have old := t _ new
  rw [card_insert_of_notMem free] at old
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Charge every marked block to a single packing of full products. Every unmarked block has a fine net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ} [DecidableEq J]

def Shadow (P : ∀ i, Rot E → Rot (F' i)) (i : J) (S : Finset (Rot E))
    (δ : ℝ) (N : ℕ) :=
  ∃ T : Finset (Rot (F' i)), T.card ≤ N ∧ ∀ X ∈ S, ∃ U ∈ T, ud (P i X) U ≤ δ

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem shadow_net (pos : 0 ≤ δ)
    (bound : ∀ T ⊆ S, (∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y)) →
      T.card ≤ N) :
    Shadow P i S δ N := by
  obtain ⟨T,u,a,y⟩ := net_exists S (fun X => op (P i X)) pos
  refine ⟨T.image (P i),card_image_le.trans (bound _ u a),?_⟩
  intro X v
  obtain ⟨Y,h,d⟩ := y X v
  exact ⟨_,mem_image_of_mem _ h,d⟩

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem PrefixGap.far (gap : PrefixGap P b S δ ρ) (sub : ∀ X ∈ S, X ∈ H)
    (norm : ∀ i ∈ b, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (room : ε + 2*(b.card:ℝ)*ρ ≤ δ) :
    UDSeparated S ε := by
  intro U u V v ne
  obtain ⟨i,w,h⟩ := gap U u V v ne
  exact lt_of_lt_of_le (lt_of_add_lt_add_right (room.trans_lt h)) (norm i w U (sub U u) V (sub V v))

theorem mark_price (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (one : 1 ∈ C)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ S ⊆ C^(l*c.card), UDSeparated S ε → S.card ≤ M) (N : ℕ) :
    ∃ b ⊆ c, N^b.card ≤ M ∧ ∀ i ∈ c, i ∉ b → Shadow P i (nearby P b C l ρ) δ N := by
  have u : 2*(c.card:ℝ)*ρ ≤ δ := (le_add_of_nonneg_left non).trans room
  obtain ⟨b,v,⟨S,y,z,x⟩,p⟩ := mark_stop act sub pos u l N
  refine ⟨b,v,x.trans (bound _ (y.trans (pow_subset_pow_right one
    (Nat.mul_le_mul_left _ (card_le_card v)))) ?_),fun i hi e =>
      shadow_net ((by positivity : 0 ≤ 2*(c.card:ℝ)*ρ).trans u) (p i hi e)⟩
  exact z.far (fun _ a => closed_word sub (y a)) (fun i h => norm i (v h)) (by
    refine le_trans ?_ room
    gcongr)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Simultaneously record the projections on all marked summands, paying the current coarse cost only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

def Cluster (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (S : Finset (Rot E)) (δ : ℝ) :=
  ∀ i ∈ b, ∀ X ∈ S, ∀ Y ∈ S, ud (P i X) (P i Y) ≤ δ

theorem Shadow.cell (sh : Shadow P i S δ N) (d : T ⊆ S) (ne : T.Nonempty) :
    ∃ A, Shrink T A N ∧ ∀ X ∈ A, ∀ Y ∈ A, ud (P i X) (P i Y) ≤ δ+δ := by
  obtain ⟨K,k,z⟩ := sh
  obtain ⟨A,u,U,_,f⟩ := large_record ne
    (p := fun X V => ud (P i X) V ≤ δ) (fun _ x => z _ (d x))
  refine ⟨A,⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ k)⟩,?_⟩
  intro X x Y y
  exact (ud.tri _ U _).trans (add_le_add (f _ x) ((ud.symm _ _).trans_le (f _ y)))

theorem cluster_many (ne : S.Nonempty) (sh : ∀ i ∈ b, Shadow P i S δ N) :
    ∃ A, Shrink S A (N^b.card) ∧ Cluster P b A (δ+δ) := by
  induction b using Finset.induction_on with
  | empty => exact ⟨S,⟨Subset.rfl,ne,by simp⟩,by simp [Cluster]⟩
  | @insert i b free ih =>
    obtain ⟨A,u,w⟩ := ih (fun _ h => sh _ (mem_insert_of_mem h))
    obtain ⟨B,v,h⟩ := (sh _ (mem_insert_self i b)).cell u.1 u.2.1
    rw [card_insert_of_notMem free,pow_succ]
    refine ⟨B,u.trans v,?_⟩
    intro j e X x Y y
    rcases mem_insert.mp e with rfl|e
    · exact h _ x _ y
    exact w _ e _ (v.1 x) _ (v.1 y)

theorem Cluster.motion (w : Cluster P b S δ) (act : Actions H P)
    (sub : ∀ X ∈ S, X ∈ H) (x : X ∈ S) (y : Y ∈ S) : Motion P b (X⁻¹*Y) δ := by
  intro i h
  rw [act.mul i (H.inv_mem (sub _ x)) (sub _ y),act.inv i (sub _ x),ud.unit_rel]
  exact w _ h _ x _ y

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
