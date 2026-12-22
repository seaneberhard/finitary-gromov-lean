/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotDesignAscent
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.IntervalPilotShellCost
public import PowerGap.IntervalPilotSkewExpect
public import PowerGap.PilotPrelude

/-! A shorter product controls the first amplification even when the mixing tolerance is larger than the squared separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem million_shift {a b : ℕ} (big : 6000001 ≤ t) (l : a+2 ≤ b) :
    1000000*invPower t b ≤ invPower t a := by
  have u := invPower_gain big (show a+1 < b by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  have v := invPower_gain big (show a < a+1 by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  linarith only [u,v]

theorem scale_move (big : 6000001 ≤ t) (a b : ℕ) :
    power t a * invPower t (a+b) = invPower t b := by
  rw [invPower,← power_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]

omit [DecidableEq (Rot E)] in
theorem wide_shell {x h y : ℕ} (big : 6000001 ≤ t) (small : 200 ≤ x)
    (large : x ≤ 9500) (heq : h = (x+x)/3) (yeq : y = h+20)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t (y+y))) (q : ℕ) :
    Feasible law q (t^6950*(4*q+1)) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  refine ⟨invPower t (y+y),t^h,mix,v,by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ y+y-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (y+y+(y+y))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An amplified family serves as the next alphabet. All original random conjugators are then single words in the enlarged symmetric set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

def coarseBlock (t q : ℕ) := t^6950*(4*q+1)

theorem block_short (big : 6000001 ≤ t) (q : ℕ) : 2*q+1 ≤ coarseBlock t q := by
  unfold coarseBlock
  have tp : 0 < t := by omega
  exact (show 2*q+1 ≤ 4*q+1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos tp _))

theorem block_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*t^13901 ≤ orbitLength t q j := by
  refine le_trans ?_ (orbit_poly big q j 20852 (by decide))
  rw [show 20852=6950+13901+1 by decide,pow_succ t (6950+13901),pow_add t 6950 13901]
  have b : (4*q+1)+(4*q+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 8 ≤ t)
    omega
  unfold coarseBlock
  calc
    _ = (t^6950*t^13901)*((4*q+1)+(4*q+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^6950*t^13901) t]; exact Nat.mul_le_mul_left _ b

omit [FiniteDimensional ℝ E] in
theorem relatives_block {a : Finset (Rot E)} (sym : D⁻¹ = D) (sub : a ⊆ D^m) :
    relatives a id ⊆ D^(m+m) := by
  rw [pow_add]
  intro V hv
  obtain ⟨⟨X,Y⟩,w,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y⟩ := mem_product.mp w
  have u : X⁻¹ ∈ (D^m)⁻¹ := mem_inv.mpr ⟨X,sub x,rfl⟩
  rw [← inv_pow,sym] at u
  exact mul_mem_mul u (sub y)

omit [DecidableEq (Rot E)] in
theorem regular_shell {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 6950) (low : invPower t u ≤ ρ)
    (high : ρ < invPower t 100) (mix : Mixes law (invPower t (u+u))) :
    Feasible law 1 (t^13901) ρ (invPower t 100) := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq (invPower _ _),invPower_mul] at a
  have w : Mixes law (ρ^2) := by
    intro B M b m s
    exact (mix _ _ b m s).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le a 2) (by norm_num)))
  obtain ⟨n,h,y,z⟩ := choose_steps ((invPower_pos big _).trans_le low)
    (invPower_pos big 100) (scale_small big) high
  refine ⟨ρ^2,n,w,le_rfl,h,y,?_,z,steps_fit big ((invPower_mono big small).trans low) y⟩
  linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg ρ)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A fixed decrement in the separation exponent. The mixing parameter is independent of the target separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [DecidableEq (Rot E)] in
theorem mixes_relax {a w : ℕ} (big : 6000001 ≤ t)
    (mix : Mixes law (invPower t w)) (fit : a ≤ w) : Mixes law (invPower t a) := by
  intro B M b m s
  exact (mix _ _ b m s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le
      (invPower_mono big fit) 2) (by norm_num)))

omit [DecidableEq (Rot E)] in
theorem stair_shell {x h y w d : ℕ} (big : 6000001 ≤ t) (small : 3*d+10 ≤ x)
    (large : d ≤ 1200) (heq : h = 2*d+10) (yeq : x = y+d)
    (fit : x+d+10 ≤ w) (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t w)) (q : ℕ) :
    Feasible law q (coarseBlock t q) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  have v' := v.trans (invPower_mono big (by omega : x+d+10 ≤ y+y))
  have mix' := mixes_relax big mix (by omega : x+d+10 ≤ w)
  refine ⟨invPower t (x+d+10),t^h,mix',v',by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ x+d+10-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (x+d+10+(x+d+10))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Lengths of successive blocks of words in the packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

def stairLength (t q j : ℕ) := t^(13901+j*6951)*(q+1)

theorem stair_le (big : 6000001 ≤ t) (q j : ℕ) :
    1 ≤ stairLength t q j :=
  Nat.mul_pos (pow_pos (by omega : 0 < t) _) (by omega)

theorem stair_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*stairLength t 1 j ≤ stairLength t q (j+1) := by
  have a : (4*q+1+(4*q+1))*(1+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 16 ≤ t)
    omega
  unfold coarseBlock stairLength
  rw [show 13901+(j+1)*6951=13901+j*6951+6950+1 by omega,
    pow_succ t (13901+j*6951+6950),pow_add t (13901+j*6951) 6950]
  calc
    _ = (t^(13901+j*6951)*t^6950)*((4*q+1+(4*q+1))*(1+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^(13901+j*6951)*t^6950) t]; exact Nat.mul_le_mul_left _ a

omit [DecidableEq (Rot E)] in
theorem stair_terminal {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 6950)
    (low : invPower t u ≤ ρ) (high : ρ < invPower t 100)
    (mix : Mixes law (invPower t (u+u))) (q : ℕ) :
    Feasible law q (stairLength t q 0) ρ (invPower t 100) := by
  obtain ⟨r,l,w,s,p,a,b,c,g⟩ := (regular_shell big small low high mix).length
  refine ⟨r,l,w,s,p,a,b,c,le_trans ?_ (Nat.mul_le_mul_right (q+1) g)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Repeat the fixed decrement, doubling the word block at each change of alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem stair_amplify {l x w d : ℕ} (big : 6000001 ≤ t)
    (small : 20 ≤ d) (large : d ≤ 1200) (start : j*d+5*d ≤ x)
    (stop : x ≤ j*d+5*d+39) (fit : x+d+10 ≤ w) (last : 11*d+80 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*(j+1))) < s.card) :
    ∃ f ⊆ D^(stairLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  induction j generalizing I R S D s q x with
  | zero =>
    rw [Nat.zero_mul] at stop
    exact amplify (invPower_pos big 100) (invPower_pos big x)
      (scale_span big (by decide) span) one sym (stair_le big _ _) diff short
      (fun _ lo hi => stair_terminal big (by omega) lo hi
        (mixes_relax big mix (by omega)) q) sub sep
      ((pack_cost big dp (le_refl (k+5))).trans_lt many)
  | succ j ih =>
    rw [Nat.succ_mul] at start stop
    let y := x-d
    have eq : x = y+d := by unfold y; omega
    let m := coarseBlock t q
    have lm : 2*q+1 ≤ m := block_short big q
    obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
      (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
      (fun _ lo hi => stair_shell big (by omega) large rfl eq fit lo hi mix q) sub sep
      ((pack_cost big dp (by omega : k+5*(j+1)+5 ≤ k+5*(j+1+1))).trans_lt many)
    let A := D^(m+m)
    have ha : 1 ∈ A := one_mem_pow one
    have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
    have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
      intro z hz
      rw [show 2*1=1+1 by decide,pow_add,pow_one]
      simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
        (by omega : 2*q ≤ m+m) (short _ hz)) ha
    have sep₂ : Separated id a (invPower t y) := fa
    obtain ⟨f,sf,af,cf⟩ := ih (x := y) (by omega) (by omega) (by omega) (by omega)
      ha ia (relatives_block sym sa) v Subset.rfl sep₂ ca
    refine ⟨f,sf.trans ?_,af,cf⟩
    unfold A
    rw [← pow_mul]
    exact pow_subset_pow_right one (stair_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One shorter step before the remaining equal increments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem stair_ramp {l x w : ℕ} (big : 6000001 ≤ t)
    (small : 800 ≤ x) (large : x ≤ 40000) (fit : x+(x+75)/76+10 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*36)) < s.card) :
    ∃ f ⊆ D^(stairLength t q 35), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let d := (x+75)/76
  let y := x-d
  have eq : x = y+d := by unfold y; omega
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => stair_shell big (by omega) (by omega : d ≤ 1200) rfl eq fit lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5*35+5 ≤ k+5*36)).trans_lt many)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := y/39) (j := 34) (k := k) big
    (by omega) (by omega) (by omega) (by omega)
    (by omega : y+y/39+10 ≤ w) (by omega) (by omega) dp
    ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big q 34)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Five intermediate scales suffice when the error exponent exceeds eleven fifths of the input separation exponent by twenty. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem short_amplify {l x : ℕ} (big : 6000001 ≤ t) (small : 800 ≤ x)
    (large : x ≤ 40000) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t (x+x/40+10)))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+180)) < s.card) (j : ℕ) :
    ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := x/40) (j := 35) (k := k) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    dp one sym diff short mix sub sep many
  exact ⟨f,sf.trans (pow_subset_pow_right one (orbit_poly big q j
    (13901+35*6951) (by decide))),af,cf⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A packing at inverse hundredth power resolution, with the same leading exponent in the logarithm of its cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem all_scales (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {a b : ℕ} (size : t^b ≤ finrank ℝ E) (fit : ((splitSize t (finrank ℝ E))+2)+(a+a)<b) :
    Mixes law (invPower t a) := by
  have dim : power t b ≤ dR E := by unfold power dR; exact_mod_cast size
  have rank : dR Q ≤ power t ((splitSize t (finrank ℝ E))+2) := by
    refine le_trans ?_ (power_mono big (by omega : (splitSize t (finrank ℝ E)) ≤ ((splitSize t (finrank ℝ E))+2)))
    unfold power dR; exact_mod_cast d.rank
  apply mixes_of_design p d
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ ((power_pos big _).trans_le dim) (power_pos big _),one_mul]
  have a : 64*(dR Q+1) ≤ 128*power t ((splitSize t (finrank ℝ E))+2) := by linarith only [rank,power_one big ((splitSize t (finrank ℝ E))+2)]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans dim

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Degree two comparison between any two orthogonal field lines outside the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

theorem ray_flip_inner (W : Rot E) (x z : E) :
    ⟪W z,x⟫ = ⟪W⁻¹ x,z⟫ := by
  change ⟪op W z,x⟫ = ⟪op W⁻¹ x,z⟫
  rw [← adjoint_inner_right (op W),adj_op_inv,real_inner_comm]

theorem ray_flip_test (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ ≤ 1)
    (fx : fieldLine J K x ≤ Qᗮ) (fy : fieldLine J K y ≤ Qᗮ)
    (orth : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ y,z⟫^2)| ≤
      (tower t 20610)⁻¹ := by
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
      dR E * (tower t 20610)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The mean squared length of one vector outside the exceptional scalar span is bounded by the normalized Hilbert–Schmidt mass. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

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
      2*‖frame B‖^2 + dR E * (tower t 20610)⁻¹ := by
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
      law.mean (fun U => ‖B (U⁻¹ x)‖^2) - dR E * (tower t 20610)⁻¹ ≤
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A degree two estimate with the Hilbert–Schmidt mass of the input as a factor in the error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable [Nontrivial E]

theorem ray_input (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (nb : ‖B‖ ≤ 1) (fx : x ∈ (forbidden J K Q)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      ‖x‖^2 * (2*‖frame B‖^2 + dR E * (tower t 20610)⁻¹) := by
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
      ‖frame C‖^2 * (2*‖frame B‖^2 + dR E * (tower t 20610)⁻¹) := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One short rotation bounds both a projected cross term and the loss on the exceptional columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

def exceptionalRatio (P : Submodule ℝ E) := (dR P + 1)*(dR E)⁻¹

omit [DecidableEq (Rot E)] in
theorem ray_ratio (P : Submodule ℝ E) :
    ‖frame P.starProjection‖^2 ≤ exceptionalRatio P :=
  (ray_frame_cut P).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_nonneg.mpr (dR_nonneg E)))

omit [DecidableEq (Rot E)] in
theorem ray_design_error [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (P : Submodule ℝ E) :
    dR E * (tower t 20610)⁻¹ ≤ exceptionalRatio P := by
  have p := dR_pos (E := E)
  have v : dR E*dR E ≤ tower t 20610 := by
    refine le_trans ?_ (polynomial_le_tower (k := 600002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul dim dim
    rw [← pow_add] at e
    unfold dR
    exact_mod_cast e
  unfold exceptionalRatio
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) p]
  exact v.trans (le_mul_of_one_le_left (tower_pos _ _).le (le_add_of_nonneg_left (dR_nonneg _)))

theorem ray_capacity (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    8*finrank ℝ Q + 8 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  have z := split_power big p.rank (by omega : (splitSize t (finrank ℝ E))+1 ≤ (splitSize t (finrank ℝ E))+2047)
  rw [pow_succ'] at z
  have lo : 1 ≤ t^(splitSize t (finrank ℝ E)) := Nat.one_le_pow _ _ tp
  have a := (Nat.mul_le_mul_right (t^(splitSize t (finrank ℝ E))) (show 16 ≤ t by omega)).trans z
  have r := d.rank
  omega

theorem ray_middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (n : ‖B‖ ≤ 1) (u : ∀ x, adjoint B x ∈ Pᗮ) :
    ∃ V ∈ (relatives S R)^(2*q), ‖frame (B*op V*adjoint B)‖^2 +
      ‖frame (P.starProjection*op V*adjoint B)‖^2 ≤
      4*‖frame B‖^2*(‖frame B‖^2 + exceptionalRatio P) := by
  let := Ready.nontrivial p
  subst P
  let P := forbidden J K Q
  have f := ray_operator big d.moments p.units (ray_capacity p d) n u
  have g := ray_operator big d.moments p.units (ray_capacity p d) P.starProjection_norm_le u
  have m := add_le_add f g
  rw [← Law.mean_add,ray_frame_adjoint] at m
  have b := ray_ratio P
  have r := ray_design_error big p.dim P
  obtain ⟨x,hx,v⟩ := atom_witness m
  refine ⟨x.2⁻¹,word_inv (relatives_inv _ _) (atom_word p d hx),v.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖frame B‖),
    mul_le_mul_of_nonneg_left r (sq_nonneg ‖frame B‖),
    mul_nonneg (sq_nonneg ‖frame B‖) (sq_nonneg ‖frame B‖)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Energy of the conditional mean on the complement of an exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

def rayMean (P : Submodule ℝ E) (a : Finset (Rot E)) := rotMean a * Pᗮ.starProjection

def rayScore (P : Submodule ℝ E) (a : Finset (Rot E)) := ‖frame (rayMean P a)‖^2

theorem rayMean_small (P : Submodule ℝ E) (h : a.Nonempty) : ‖rayMean P a‖ ≤ 1 :=
  mul_small (small_rotMean h) Pᗮ.starProjection_norm_le

theorem rayMean_image (P : Submodule ℝ E) (a : Finset (Rot E)) (x : E) :
    adjoint (rayMean P a) x ∈ Pᗮ := by
  rw [rayMean,transpose_mul,proj_adj]
  exact Pᗮ.starProjection_apply_mem _

theorem ray_frame_left (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (B*C)‖^2 ≤ ‖frame C‖^2 := by
  rw [frame,norm_smul,mul_pow,frame,norm_smul,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b,vec_norm b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) p)

theorem ray_frame_right (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (C*B)‖^2 ≤ ‖frame C‖^2 := by
  rw [← ray_frame_adjoint (C*B),transpose_mul,← ray_frame_adjoint C]
  exact ray_frame_left ((adjoint.norm_map _).le.trans p) _

theorem ray_project (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame (M*P.starProjection)⟫ = ⟪frame (D*P.starProjection),frame M⟫ := by
  rw [frame_inner,frame_inner,transpose_mul,proj_adj,← mul_assoc,tau_comm,← mul_assoc]

theorem ray_dot_split (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame M⟫ = ⟪frame (D*P.starProjection),frame M⟫ +
      ⟪frame (D*Pᗮ.starProjection),frame M⟫ := by
  rw [show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,mul_sub,mul_one,frame_sub,inner_sub_left]
  ring

theorem ray_score_split (P : Submodule ℝ E) (D : E →L[ℝ] E) :
    ‖frame D‖^2 = ‖frame (D*P.starProjection)‖^2 + ‖frame (D*Pᗮ.starProjection)‖^2 := by
  have eq (W : Submodule ℝ E) :
      ⟪frame (D*W.starProjection),frame D⟫ = ‖frame (D*W.starProjection)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,ray_project W _ D,mul_assoc]
    have f : W.starProjection * W.starProjection = W.starProjection := by
      ext x
      exact starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)
    rw [f]
  rw [← real_inner_self_eq_norm_sq (frame D),ray_dot_split P D D,eq P,eq Pᗮ]

theorem ray_score_le (P : Submodule ℝ E) (a : Finset (Rot E)) : rayScore P a ≤ meanScore a :=
  ray_frame_right Pᗮ.starProjection_norm_le _

theorem ray_score_cost (P : Submodule ℝ E) (h : a.Nonempty) :
    meanScore a ≤ rayScore P a + exceptionalRatio P := by
  rw [meanScore,ray_score_split P,add_comm]
  exact add_le_add le_rfl ((ray_frame_left (small_rotMean h) _).trans (ray_ratio P))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
