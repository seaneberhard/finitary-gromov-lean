/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctDiscReturnStart
public import PowerGap.SuccinctFieldColumn
public import PowerGap.SuccinctFirstMoment
public import PowerGap.SuccinctGramTrace
public import PowerGap.SuccinctProjectedSkew
public import PowerGap.SuccinctScoreOdds
public import PowerGap.SuccinctSymLaw

/-! A normalized Hilbert–Schmidt packing from the entropy price by the near-scalar estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem close_bias [Nontrivial E] (J : E →L[ℝ] E) (X Y : Rot E)
    (h : separation X Y ≤ ε+ε) :
    1 - bias J (X⁻¹*Y) ≤ 2*ε^2 := by
  have y := pow_le_pow_left₀ (show 0 ≤ separation X Y from norm_nonneg _) h 2
  rw [separation,norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at y
  linarith only [y,real_le_bias J (X⁻¹*Y)]

theorem Ready.scaled_packing [DecidableEq (Rot E)] {u : ℕ} (dim : finrank ℝ E ≤ t^(2122989+u)) (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t u) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^2122995) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) := by
  let := Ready.nontrivial p
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^4245994)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  obtain ⟨s,sub,ap,net⟩ := net_exists S (fun x => point (R x)) l.le
  refine ⟨s,sub,?_,ap⟩
  by_contra! small
  have f := net_to_cells S (fun x => point (R x)) le_rfl net
  obtain ⟨a,_,ha,z,w⟩ := select_data ne (add_nonneg l.le l.le) (f.trans small)
    (fun x => op (R x)) ((weak big).ρ 0)
  obtain ⟨x,hx⟩ := ha
  have g := near_scalar_price (u := u) big dim p.units (R x) (R := R) (a := a)
    (fun y hy => (close_bias J (R x) (R y) (w x hx y hy)).trans v)
  have r := (p.bits.trans z).trans (Nat.mul_le_mul_left _ g)
  rw [← pow_add] at r
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (scalar_price_loss big finrank_pos)).not_ge r

theorem Ready.letter_packing [DecidableEq (Rot E)] (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t 877012) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^2122995) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) :=
  Ready.scaled_packing (u := 877012) p.dim p l v

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Variance around the mean and the number of letters in a ball with small diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

theorem mean_variance [Nontrivial E] (h : a.Nonempty) :
    (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) = 1-meanScore a := by
  simp only [norm_sub_sq_real,point_unit,expect_sub_distrib,← mul_expect,mean_id,expect_const h,
    expect_add_distrib]
  rw [meanScore]
  ring

theorem half_small {I : Type} {s : Finset I}
    {f : I → ℝ} (n : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (p : 0 < r)
    (low : 𝔼 i ∈ s, f i ≤ r/2) :
    ∃ b ⊆ s, s.card ≤ 2*b.card ∧ ∀ i ∈ b, f i ≤ r := by
  classical
  let b := s.filter fun i => f i ≤ r
  refine ⟨b,filter_subset _ _,?_,fun _ x => (mem_filter.mp x).2⟩
  have t := sum_le_sum (s := s) (g := f) (f :=
    fun i => r - (if f i ≤ r then r else 0)) (by
      intro i w
      split_ifs with k
      · rw [sub_self]; exact n i w
      · rw [sub_zero]; exact (not_le.mp k).le)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← card_mul_expect] at t
  have z : (s.card:ℝ)*r ≤ (2*b.card)*r := by
    change (s.card:ℝ)*r - b.card*r ≤ _ at t
    linarith only [t,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) s.card)]
  exact_mod_cast le_of_mul_le_mul_right z p

theorem half_diameter [Nontrivial E] (h : a.Nonempty) (p : 0 < ε)
    (high : 1-meanScore a ≤ ε^2/32) :
    ∃ b ⊆ a, a.card ≤ 2*b.card ∧ ∀ X ∈ b, ∀ Y ∈ b, separation X Y ≤ ε/2 := by
  have k : (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) ≤ (ε/4)^2/2 := by
    rw [mean_variance h]
    linarith only [high]
  obtain ⟨b,sub,n,g⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) k
  have y (X : Rot E) (w : X ∈ b) : ‖point X-frame (rotMean a)‖ ≤ ε/4 :=
    le_of_sq_le_sq (g X w) (by positivity)
  refine ⟨b,sub,n,?_⟩
  intro X x Y z
  exact (norm_sub_le_norm_sub_add_norm_sub _ (frame (rotMean a)) _).trans (by
    rw [norm_sub_rev _ (point Y)]
    linarith only [y X x,y Y z])

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Distinguish translates of a concentrated cluster after rounding to a polynomially finer net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {I : Type} {s : Finset I} {A : I → Rot E} {r : ℝ}

theorem product_apart (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    {i j : I} (x : i ∈ s) (y : j ∈ s) (w : X ∈ a) (v : Y ∈ a)
    (h : separation (A i*X) (A j*Y) ≤ δ+δ) : i = j ∧ X = Y := by
  have k : i = j := by
    by_contra ne
    have q := separation_tri (A i*X) (A j*Y) (A j*X)
    rw [separation_right,separation_left] at q
    linarith only [h,q,gap,diam Y v X w,sep i x j y ne]
  subst j
  rw [separation_left] at h
  exact ⟨rfl,by_contra fun ne => (ap X w Y v ne).not_ge (by linarith only [fine,h])⟩

theorem translate_count (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    (cl : ∀ i ∈ s, ∀ X ∈ a, ∃ Z ∈ c, separation (A i*X) Z ≤ δ) :
    s.card*a.card ≤ c.card := by
  have ex : ∀ z ∈ s ×ˢ a, ∃ Z ∈ c, separation (A z.1*z.2) Z ≤ δ :=
    fun z w => cl z.1 (mem_product.mp w).1 z.2 (mem_product.mp w).2
  choose! g f u using ex
  rw [← card_product]
  refine card_le_card_of_injOn g f ?_
  intro x hx y hy h
  have q := u x hx
  rw [h] at q
  have m := u y hy
  rw [separation_symm] at m
  have z := product_apart sep ap diam fine gap (mem_product.mp hx).1 (mem_product.mp hy).1
    (mem_product.mp hx).2 (mem_product.mp hy).2
    ((separation_tri _ _ _).trans (add_le_add q m))
  exact Prod.ext z.1 z.2

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Every sufficiently large subfamily of the orbit has its mean bounded away from the unit sphere. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem mean_ceiling (p : Ready big i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (tiny : 2*ε^2 ≤ invPower t 877012)
    (fine : 2*fixedFine t ≤ fixedS t) (gap : 4*fixedFine t ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^2122995) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,more,ap⟩ := Ready.letter_packing p ep tiny
  obtain ⟨x,w⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^2122995)).trans more)
  let T (y : A) := (R x)⁻¹ * R y
  have sep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ε < separation (T y) (T z) := by
    intro y hy z hz d
    rw [show separation (T y) (T z) = separation (R y) (R z) from separation_left _ _ _]
    exact ap y hy z hz d
  have far : Apart f (fixedS t) :=
    fun _ e _ g d => o.apart _ (sub (sf e)) _ (sub (sf g)) d
  have len : 1 ≤ orbitLength t q j :=
    (show 1 ≤ q+1 by omega).trans (by simpa using orbit_poly big q j 0 (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count sep far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    have u : T y ∈ relatives S R :=
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨ss w,ss hy⟩,rfl⟩
    refine pow_subset_pow_right (Ready.has_one p)
      (show 1+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_one]
    exact mul_mem_mul u (o.words (sub (sf hx)))
  have b := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at b
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge b

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One quantitative step on a separated subfamily using the same conjugation law and the same net in every round. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.ascend_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low : 1 ≤ r₀) (top : r₀ ≤ 2121799)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t r₀ ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t r₀ <
        (1+meanScore a)^2*meanScore f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := Design.middle p d ne
  obtain ⟨g,into,cl⟩ := orbit_round big (Ready.has_one p) (relatives_inv _ _) o hu sub
  have ep := invPower_pos big r₀
  have h' : invPower t r₀ ≤ 1 :=
    (invPower_tiny big low).trans (by norm_num)
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact mean_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (last_room big (t^32)) ((score_resolution big (t^32) p.dim).trans (invPower_mono big top)) h' ep start cl into
    (by positivity) b'
    ((ascent_pay big k).trans (mul_le_mul_of_nonneg_left (invPower_mono big top) (by norm_num)))
    (m.trans (add_le_add_right prec _))

theorem Design.accurate (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t 2000 := by
  have dim : power t ((splitSize t (finrank ℝ E))+2047) ≤ dR E :=
    Nat.cast_le.mpr (split_power big p.rank le_rfl)
  have rank : dR Q ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr d.rank
  exact score_precision_at (by omega) big dim rank

theorem Design.ascend (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t 2000 ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t 2000 <
        (1+meanScore a)^2*meanScore f :=
  Design.ascend_at p d (by decide) (by decide) (Design.accurate p d) o sub ne size start

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An integer schedule for a factor of 1.999875 per round. At each rounding step the loss in cardinality is squared and multiplied by a fixed power of two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t j k n w z : ℕ}

def charges (t k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => 2*charges t k i+t^4

theorem charges_id (t k n : ℕ) : charges t k n+t^4 = 2^n*(k+t^4) := by
  induction n with
  | zero => simp [charges]
  | succ n ih => rw [charges,pow_succ' 2 n,mul_assoc,← ih]; omega

theorem charges_room (p : 0 < t) (lc : k+t^4 ≤ t^j) (nsmall : 2^n ≤ t^z)
    (lm : w ≤ n) : charges t k w+1 ≤ t^(z+j) := by
  have u : 1 ≤ t^4 := pow_pos p _
  refine (Nat.add_le_add_left u _).trans ?_
  rw [charges_id,pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) lm).trans nsmall) lc

def rounds (t w : ℕ) := ((Nat.log 2 (t^w)+1)*8000)/7999+1

theorem gain_block : (2:ℝ)^7999 ≤ (15999/8000:ℝ)^8000 := by
  have b := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -(1/16000)) 8000
  have h : (1/2:ℝ) ≤ (1 + -(1/16000:ℝ))^8000 := by
    refine le_trans ?_ b
    norm_num
  rw [show (15999/8000:ℝ) = (2:ℝ)*(1 + -(1/16000:ℝ)) by norm_num,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show 8000=7999+1 by decide,pow_succ (2:ℝ) 7999,mul_assoc,one_div,mul_inv_cancel₀ (by norm_num),mul_one]

theorem rounds_growth (t w : ℕ) :
    power t w < (15999/8000:ℝ)^rounds t w := by
  let a := Nat.log 2 (t^w)+1
  have h : power t w < (2:ℝ)^a := by
    unfold power a
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t^w)
  have b : a*8000 ≤ 7999*rounds t w := by unfold rounds a; omega
  apply lt_of_pow_lt_pow_left₀ 8000 (by positivity)
  refine (pow_lt_pow_left₀ h (by unfold power; positivity) (by decide : 8000 ≠ 0)).trans_le ?_
  rw [← pow_mul,← pow_mul,mul_comm (rounds t w),pow_mul _ 8000]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) gain_block _)

theorem rounds_length (big : 6000001 ≤ t) (fit : (w+42)*8000 ≤ z*7999) :
    2^rounds t w ≤ t^z := by
  let a := Nat.log 2 (t^w)
  have b : rounds t w * 7999 ≤ (a+2)*8000 := by
    unfold rounds
    rw [Nat.add_mul,Nat.one_mul]
    refine (Nat.add_le_add (Nat.div_mul_le_self ((a+1)*8000) 7999)
      (by decide : 7999 ≤ 8000)).trans_eq ?_
    ring
  have p : 0 < t := by omega
  have h : 2^(a+2) ≤ t^(w+42) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (pow_pos p w).ne')
      ((by decide : 2^2 ≤ 6000001^42).trans (Nat.pow_le_pow_left big 42))
  apply (Nat.pow_le_pow_iff_left (by decide : 7999 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide) b).trans ?_
  rw [pow_mul]
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right p fit

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A geometric restart for short averages. The mass going back to the identity does not depend on the test function. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

def restartMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1+1,p.1.2*p.2.2)

def restartAtoms (μ ν : Law E) := (μ.atoms ×ˢ ν.atoms).image restartMark

def restartMass (μ ν : Law E) (i : Mark E) :=
  ∑ p ∈ μ.atoms ×ˢ ν.atoms, if restartMark p = i then μ.mass p.1 * ν.mass p.2 else 0

theorem restart_eval (μ ν : Law E) (f : Rot E → ℝ) :
    ∑ i ∈ restartAtoms μ ν, restartMass μ ν i * f i.2 =
      μ.mean (fun U => ν.mean (fun V => f (U*V))) := by
  unfold restartMass
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ μ.atoms ×ˢ ν.atoms, μ.mass p.1 * ν.mass p.2 * f (restartMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left
        (show restartMark p ∈ restartAtoms μ ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product]
      simp only [Law.mean,smul_eq_mul,mul_sum,restartMark,mul_assoc]

theorem restart_pos (μ ν : Law E) (i : Mark E) : 0 ≤ restartMass μ ν i :=
  sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (μ.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl

theorem restart_ne (μ ν : Law E) {i : Mark E} (hi : i ∈ restartAtoms μ ν) :
    i ≠ (0,1) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  simp [restartMark]

def restarted (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1) : Law E where
  atoms := insert (0,1) (restartAtoms μ ν)
  mass := fun i => if i = (0,1) then θ else (1-θ)*restartMass μ ν i
  pos := fun i _ => by
    split
    · exact tp
    exact mul_nonneg (sub_nonneg.mpr ts) (restart_pos _ _ _)
  total := by
    rw [sum_insert (fun h => restart_ne μ ν h rfl),ite_eq_left rfl]
    have h : ∑ i ∈ restartAtoms μ ν, restartMass μ ν i = 1 := by
      simpa only [mul_one,Law.mean_const] using restart_eval μ ν (fun _ => 1)
    rw [sum_congr (s₂ := restartAtoms μ ν) (g := fun i => (1-θ)*restartMass μ ν i)
      rfl (fun i hi => ite_eq_right (restart_ne μ ν hi)),← mul_sum,h]
    ring

theorem restarted_mean (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1) (f : Rot E → ℝ) :
    (restarted μ ν tp ts).mean f =
      θ*f 1 + (1-θ)*μ.mean (fun U => ν.mean (fun V => f (U*V))) := by
  rw [← restart_eval μ ν f]
  unfold Law.mean restarted
  simp only [smul_eq_mul,sum_insert (show (0,1) ∉ restartAtoms μ ν from
    fun h => restart_ne μ ν h rfl)]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (restart_ne μ ν hi),mul_assoc]

theorem restarted_short (one : 1 ∈ H) (tp : 0 ≤ θ) (ts : θ ≤ 1)
    (s : μ.Short H q) (r : ν.Short H n) : (restarted μ ν tp ts).Short H (q+n+1) := by
  intro i hi
  rw [mem_marks]
  rcases mem_insert.mp (show i ∈ insert (0,1) (restartAtoms μ ν) from hi) with w|w
  · subst i; simp
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp w
  obtain ⟨a,b⟩ := mem_marks.mp (s (mem_product.mp h).1)
  obtain ⟨c,d⟩ := mem_marks.mp (r (mem_product.mp h).2)
  change x.1+y.1+1 ≤ q+n+1 ∧ x.2*y.2 ∈ H^(x.1+y.1+1)
  rw [pow_succ,pow_add]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add a c) _,by simpa using Finset.mul_mem_mul (Finset.mul_mem_mul b d) one⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Degree two comparison between any two orthogonal field lines outside the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

theorem ray_flip_inner (W : Rot E) (x z : E) :
    ⟪W z,x⟫ = ⟪W⁻¹ x,z⟫ := by
  change ⟪op W z,x⟫ = ⟪op W⁻¹ x,z⟫
  rw [← adjoint_inner_right (op W),adj_op_inv,real_inner_comm]

theorem ray_flip_test (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ ≤ 1)
    (fx : fieldLine J K x ≤ Qᗮ) (fy : fieldLine J K y ≤ Qᗮ)
    (orth : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ y,z⟫^2)| ≤
      (tower t 480810)⁻¹ := by
  let V := negateOn (fieldLine J K (x-y))
  have v := field_sign s (field_sub fx fy)
  have flip : V⁻¹ x = y := by
    rw [show V⁻¹ = V from negateOn_inv _]
    exact field_swap s (nx.trans ny.symm) orth
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have d := h V v fit (fun _ => z) (fun _ => x) (fun _ => nz) (fun _ => nx.le)
  have q (U : Rot E) : ⟪(V*U) z,x⟫ = ⟪U⁻¹ y,z⟫ := by
    rw [ray_flip_inner,mul_inv_rev,show (U⁻¹ * V⁻¹) x = U⁻¹ (V⁻¹ x) from rfl,flip]
  have m (U : Rot E) : ⟪U z,x⟫ = ⟪U⁻¹ x,z⟫ := ray_flip_inner _ _ _
  unfold testProd at d
  simp only [prod_const,card_univ,Fintype.card_fin,q] at d
  simpa only [m] using d

theorem ray_square_sum {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E) (B : E →L[ℝ] E)
    (x : E) : ‖B x‖^2 = ∑ i, ⟪x,adjoint B (b i)⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner (B x) (B x)]
  exact sum_congr rfl fun i _ => by
    rw [adjoint_inner_right,sq,real_inner_comm (b i) (B x)]

theorem ray_compare (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nb : ‖B‖ ≤ 1)
    (fx : fieldLine J K x ≤ Qᗮ) (fy : fieldLine J K y ≤ Qᗮ)
    (orth : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) - law.mean (fun U => ‖B (U⁻¹ y)‖^2) ≤
      dR E * (tower t 480810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    (ray_flip_test big h s nx ny (nz i) fx fy orth))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The mean squared length of one vector outside the exceptional scalar span is bounded by the normalized Hilbert–Schmidt mass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

theorem ray_bessel (P : Submodule ℝ E) (x : E) :
    ∑ i, ⟪((stdOrthonormalBasis ℝ P) i : E),x⟫^2 ≤ ‖x‖^2 := by
  let b := stdOrthonormalBasis ℝ P
  have eq (i) : ⟪(b i:E),x⟫ = ⟪b i,P.orthogonalProjectionOnto x⟫ := by
    change _ = ⟪(b i:E),P.starProjection x⟫
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (b i).prop]
  change ∑ i, ⟪(b i:E),x⟫^2 ≤ _
  simp_rw [eq]
  rw [b.sum_sq_inner_right]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le x) _

theorem ray_sum (P : Submodule ℝ E) (B : E →L[ℝ] E) :
    ∑ i, ‖B ((stdOrthonormalBasis ℝ P) i)‖^2 ≤ ‖vec B‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  have e : ‖vec (adjoint B)‖^2 = ‖vec B‖^2 := by
    rw [vec_square,vec_square,adjoint_adjoint,realTr_comm]
  simp_rw [ray_square_sum b B]
  rw [sum_comm,← e,vec_norm b]
  exact sum_le_sum fun _ _ => ray_bessel P _

theorem ray_total (P : Submodule ℝ E) (B : E →L[ℝ] E) (law : Law E) :
    ∑ i, law.mean (fun U => ‖B (U⁻¹ ((stdOrthonormalBasis ℝ P) i:E))‖^2) ≤ ‖vec B‖^2 := by
  rw [← expect_sum]
  apply Law.mean_le
  intro U
  refine (ray_sum P (B*op U⁻¹)).trans_eq ?_
  rw [vec_square,vec_square,transpose_mul,mul_assoc,realTr_comm,
    mul_assoc,adj_op_inv,mul_assoc B,← map_mul op,mul_inv_cancel,map_one,mul_one]

theorem ray_unit [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nx : ‖x‖ = 1) (nb : ‖B‖ ≤ 1) (fx : x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      2*‖frame B‖^2 + dR E * (tower t 480810)⁻¹ := by
  let F := forbidden J K Q
  let P := (F ⊔ fieldLine J K x : Submodule ℝ E)ᗮ
  let b := stdOrthonormalBasis ℝ P
  have count : dR E ≤ 2*dR P := by
    have k : finrank ℝ F ≤ 4*finrank ℝ Q := forbidden_rank _ _ _
    have v := line_rank_le J K x
    have w := add_rank_bound F (fieldLine J K x)
    have z := finrank_add_finrank_orthogonal (F ⊔ fieldLine J K x : Submodule ℝ E)
    unfold dR P
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*finrank ℝ ↥(F ⊔ fieldLine J K x : Submodule ℝ E)ᗮ)
  have e (i) :
      law.mean (fun U => ‖B (U⁻¹ x)‖^2) - dR E * (tower t 480810)⁻¹ ≤
      law.mean (fun U => ‖B (U⁻¹ (b i:E))‖^2) := by
    have m : (b i:E) ∈ (forbidden J K Q)ᗮ :=
      orthogonal_le (show F ≤ F ⊔ fieldLine J K x from le_sup_left) (b i).prop
    have p : (b i:E) ∈ (fieldLine J K x)ᗮ :=
      orthogonal_le (show fieldLine J K x ≤ F ⊔ fieldLine J K x from le_sup_right) (b i).prop
    have k := ray_compare big h s nx (show ‖(b i:E)‖ = 1 from b.orthonormal.norm_eq_one i)
      nb (field_free s fx) (field_free s m) (perp_symmetry (field_orthogonal s p))
    exact sub_le_comm.mp k
  have a := (sum_le_sum (s := univ) (fun i _ => e i)).trans (ray_total P B law)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,vec_scale] at a
  have p : 0 < dR P := by linarith only [count,dR_pos (E := E)]
  apply le_of_mul_le_mul_left _ p
  unfold dR at *
  linarith only [a,mul_le_mul_of_nonneg_right count (sq_nonneg ‖frame B‖)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A degree two estimate with the Hilbert–Schmidt mass of the input as a factor in the error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E]

theorem ray_input (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nb : ‖B‖ ≤ 1) (fx : x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      ‖x‖^2 * (2*‖frame B‖^2 + dR E * (tower t 480810)⁻¹) := by
  by_cases z : x = 0
  · simp [z,Law.mean_const]
  have p := norm_pos_iff.mpr z
  let y := ‖x‖⁻¹ • x
  have n : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne']
  have f (U : Rot E) : ‖B (U⁻¹ x)‖^2 = ‖x‖^2*‖B (U⁻¹ y)‖^2 := by
    have m : ‖x‖ • y = x := smul_inv_smul₀ p.ne' _
    rw [← mul_pow,← show ‖‖x‖ • B (U⁻¹ y)‖ = ‖x‖*‖B (U⁻¹ y)‖ by
      rw [norm_smul,Real.norm_of_nonneg p.le],← map_smul,← map_smul,m]
  simp_rw [f]
  rw [expect_scale]
  exact mul_le_mul_of_nonneg_left (ray_unit big h s dim n nb
    ((forbidden J K Q)ᗮ.smul_mem _ fx)) (sq_nonneg _)

theorem ray_operator (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nb : ‖B‖ ≤ 1) (fc : ∀ x, C x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖frame (B*op U⁻¹*C)‖^2) ≤
      ‖frame C‖^2 * (2*‖frame B‖^2 + dR E * (tower t 480810)⁻¹) := by
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  rw [← expect_scale,← mul_assoc,← vec_scale]
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← vec_scale,vec_norm b]
  rw [expect_sum,sum_mul]
  exact sum_le_sum fun i _ => ray_input big h s dim nb (fc (b i))

omit [Nontrivial E] in
theorem ray_frame_adjoint (B : E →L[ℝ] E) : ‖frame (adjoint B)‖^2 = ‖frame B‖^2 := by
  rw [frame_square,frame_square,adjoint_adjoint,tau_comm]

omit [Nontrivial E] in
theorem ray_frame_cut (P : Submodule ℝ E) :
    ‖frame P.starProjection‖^2 ≤ dR P * (dR E)⁻¹ := by
  rw [frame_square,proj_adj]
  exact (le_abs_self _).trans (proj_thin P _ P.starProjection_norm_le)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A degree two comparison for a fixed input and an arbitrary admissible rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem shift_entry (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nz : ‖z‖ ≤ 1) (v : Admissible Q J K V) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ (V⁻¹ x),z⟫^2)| ≤
      (tower t 480810)⁻¹ := by
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have d := h V v fit (fun _ => z) (fun _ => x) (fun _ => nz) (fun _ => nx)
  have q (U : Rot E) : ⟪(V*U) z,x⟫ = ⟪U⁻¹ (V⁻¹ x),z⟫ := by
    rw [ray_flip_inner,mul_inv_rev,show (U⁻¹ * V⁻¹) x = U⁻¹ (V⁻¹ x) from rfl]
  have m (U : Rot E) : ⟪U z,x⟫ = ⟪U⁻¹ x,z⟫ := ray_flip_inner _ _ _
  unfold testProd at d
  simp only [prod_const,card_univ,Fintype.card_fin,q] at d
  simpa only [m] using d

theorem shift_kernel (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1) (v : Admissible Q J K V) :
    law.mean (fun U => ‖B (U⁻¹ (V⁻¹ x))‖^2) - law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      dR E * (tower t 480810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    ((abs_sub_comm _ _).le.trans (shift_entry big h nx (nz i) v)))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Extract the component on the good subspace by applying one field-line reflection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem kernel_flip (s : ScalarList J K) (p : P = forbidden J K Q) (x : E) :
    ∃ V : Rot E, Admissible Q J K V ∧ x - V⁻¹ x = (2:ℝ) • Pᗮ.starProjection x := by
  subst P
  let P := forbidden J K Q
  let z := Pᗮ.starProjection x
  have h : z ∈ Pᗮ := Pᗮ.starProjection_apply_mem _
  let V := negateOn (fieldLine J K z)
  have o := CutGram.full_line s h
  have a : V (P.starProjection x) = P.starProjection x :=
    negateOn_fix (perp_symmetry o (P.starProjection_apply_mem _))
  have b : V z = -z := negateOn_flip (fieldLine_self _ _ _)
  refine ⟨V,field_sign s (field_free s h),?_⟩
  have v : x = P.starProjection x + z :=
    (starProjection_add_starProjection_orthogonal (K := P) x).symm
  rw [show V⁻¹ = V from negateOn_inv _]
  change x - V x = (2:ℝ) • z
  calc
    x - V x = (P.starProjection x + z) - V (P.starProjection x + z) := congrArg (fun y => y - V y) v
    _ = _ := by rw [map_add,a,b,two_smul];abel

omit [FiniteDimensional ℝ E] in
theorem kernel_diff (law : Law E) (A : E →L[ℝ] E) {u v w : E}
    (p : u-v = (2:ℝ) • w) :
    2*law.mean (fun U => ‖A (U⁻¹ w)‖^2) ≤
      law.mean (fun U => ‖A (U⁻¹ u)‖^2) + law.mean (fun U => ‖A (U⁻¹ v)‖^2) := by
  rw [← Law.mean_add,← expect_scale]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  have q := norm_sub_le (A (i.2⁻¹ u)) (A (i.2⁻¹ v))
  rw [← map_sub,← map_sub,p,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)] at q
  linarith only [pow_le_pow_left₀ (by positivity) q 2,
    sq_nonneg (‖A (i.2⁻¹ u)‖-‖A (i.2⁻¹ v)‖)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
