/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.IntervalPilotFlatPair
public import PowerGap.IntervalPilotLocalRigidity
public import PowerGap.IntervalPilotPowerFilter
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.PilotPrelude
public import PowerGap.TraceBlock

/-! Refine a coarser net once at the lower dimension. The bound works even if the original separation already exceeds the coarse radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

theorem cell_refine (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r)
    (u : ∀ X ∈ a, separation X U ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    a.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply count_local units p small sn fit
  · intro Z z
    obtain ⟨V,v,rfl⟩ := mem_image.mp z
    rw [show f V=U⁻¹*V from rfl,relative_norm]
    exact (op_le_separation V U).trans ((mul_le_mul_of_nonneg_left
      (u _ v) (sqrt_nonneg _)).trans radius)
  · intro X x Y y ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    refine low.trans_lt (lt_of_lt_of_le ?_ (separation_le _ _))
    unfold f
    rw [separation_left]
    exact ap V v W w (fun e => ne (congrArg f e))
  intro X x Y y ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp x
  obtain ⟨W,w,rfl⟩ := mem_image.mp y
  have h : (f V)⁻¹*f W = V⁻¹*W := by unfold f; group
  rw [h]
  apply pair _ v _ w (fun e => ne (congrArg f e))
  rw [two_mul]
  exact (separation_tri V U W).trans (add_le_add (u _ v)
    ((separation_symm _ _).le.trans (u _ w)))

theorem thin_net (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r) (cp : 0 ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    ∃ b ⊆ a, Apart b (max δ c) ∧
      a.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a cp
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun U u V v ne => max_lt (ap U (n.subset u) V (n.subset v) ne)
    (n.apart U u V v ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ u).1) _ ?_
  intro X _
  apply cell_refine (U := X) units (ap.restrict (filter_subset _ _)) sn fit low p small radius
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  intro Y y Z z
  exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Between two consecutive resolutions insert a third scale, leaving room both to count conjugators and to assign translated words injectively to the final net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t q i j h k n N l : ℕ}

def dyadic (t k : ℕ) := ((tower t 4)^k)⁻¹

def resolution (t j : ℕ) := dyadic t (2*j+1)

def intermediate (t j : ℕ) := dyadic t (2*j+2)

theorem dyadic_pos (t k : ℕ) : 0 < dyadic t k := inv_pos.mpr (pow_pos (tower_pos _ _) _)

theorem dyadic_small (t k : ℕ) : dyadic t k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (tower_one _ _))

theorem dyadic_step (t k : ℕ) : tower t 4 * dyadic t (k+1) = dyadic t k := by
  rw [dyadic,dyadic,pow_succ',mul_inv,← mul_assoc,mul_inv_cancel₀ (tower_pos _ _).ne',one_mul]

theorem inter_step (t j : ℕ) :
    tower t 4 * intermediate t j = resolution t j := dyadic_step _ _

theorem resolution_step (t j : ℕ) :
    tower t 4 * resolution t (j+1) = intermediate t j := by
  rw [resolution,intermediate,show 2*(j+1)+1=2*j+2+1 by omega,dyadic_step]

theorem dyadic_fits (big : 6000001 ≤ t) (k : ℕ) (i : ℕ)
    (cap : k ≤ 10000000) (v : i ≤ 80000) :
    i*power t k ≤ tower t 4 := by
  have h : (i:ℝ) ≤ tower t 3 := (show (i:ℝ) ≤ 80000 by
    exact_mod_cast v).trans (tower_big big _ (by decide))
  exact (mul_le_mul h (polynomial_le_tower big cap 3 (by decide))
    (power_pos big _).le (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem inter_room (big : 6000001 ≤ t) (j d : ℕ) :
    8*(power t (powerLength t d)*intermediate t j) ≤ resolution t j := by
  have := powerLength_hi t d
  rw [← mul_assoc,← inter_step]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big (powerLength t d) 8 (by omega) (by decide))
      (dyadic_pos _ _).le

theorem last_room (big : 6000001 ≤ t) (j : ℕ) :
    2*resolution t (j+1) ≤ intermediate t j := by
  rw [← resolution_step]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big big _ (by decide))) (dyadic_pos _ _).le

theorem resolution_floor (big : 6000001 ≤ t) (a : j ≤ t^20450) :
    (tower t 20460)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^20450 := Nat.one_le_pow _ _ (by omega)
  have k : 2*j+1 ≤ t^20451 := by
    rw [pow_succ' t 20450]
    exact le_trans (by omega : 2*j+1 ≤ 3*t^20450) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem orbit_fit (big : 6000001 ≤ t) (a : j ≤ t^20450) :
    1+resolution t j/8 ≤ 2^(t^20470)*(resolution t j/8) := by
  have m : 9*tower t 20460 ≤ tower t 20470 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 20460 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 20470 * resolution t j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (resolution_floor big a) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : resolution t j ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The counting scale remains coarser than the original cover, even with a zero design length parameter. The additive one is paid for by the scalar track bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t q i j h k n N l : ℕ}

theorem track_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h ≤ (tower t 20725)⁻¹ := by
  have b := tower_big big 20835 (by decide)
  have a := (stepError_hold (le_trans (by norm_num) b) (block_δ big i).le
    (block_limit big i) st).2
  have g := ((stageCount_range big hi).2.trans_lt (by norm_num : (1:ℝ)/80000 < 1))
  change 20*tower t 20835^6*blockTrack t i h ≤ _ at a
  have m : tower t 20725 ≤ 20*tower t 20835^6 := by
    refine (tower_mono big (by decide : 20725 ≤ 20835)).trans ?_
    have k := le_self_pow₀ (tower_one t 20835) (by decide : (6:ℕ) ≠ 0)
    exact k.trans (le_mul_of_one_le_left (pow_nonneg (tower_pos _ _).le _) (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_comm]
  exact (mul_le_mul_of_nonneg_right m (track_positive big _ _).le).trans (a.trans g.le)

theorem length_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 20725)⁻¹) (step : j ≤ t^20450) :
    orbitLength t q j * blockTrack t i h ≤ tower t 20610 * (2*(tower t 20725)⁻¹) := by
  have a : (↑(orbitLength t q j):ℝ) ≤ tower t 20610*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast orbit_upper big q step
  refine (mul_le_mul_of_nonneg_right a (track_positive big _ _).le).trans ?_
  rw [mul_assoc,add_mul,one_mul,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le

theorem small_margin {x y : ℝ} (p : 80000 ≤ x) (b : x^3 ≤ y) :
    16*(x*(2*y⁻¹)) + 2*y⁻¹ ≤ x⁻¹ := by
  have a : 0 < x := by linarith
  have c := (pow_pos a 3).trans_le b
  rw [← mul_assoc x,← mul_assoc (16:ℝ),← add_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ c a,one_mul]
  refine le_trans ?_ b
  nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg x),mul_le_mul_of_nonneg_right p a.le,a]

theorem width_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 20725)⁻¹) (step : j ≤ t^20450) :
    adjustedWidth t i h (orbitLength t q j) ≤ resolution t j := by
  have r : tower t 20725 ≤ ((↑(2^(t^287375):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 20725 ≤ 287375)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 20460 ≤ 20610))).trans (resolution_floor big step))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Telescope exactly t^20450 steps. The endpoint bound equals the product of the allowable factors, so a strict excess at every step is impossible. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1500000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

theorem telescope_card {f : ℕ → ℕ} {N A : ℕ} (p : 0 < N) (start : 1 ≤ f 0)
    (stop : f N ≤ 2^(A*N)) : ∃ j < N, f (j+1) ≤ 2^A*f j := by
  by_contra! h
  have g (i : ℕ) (l : i ≤ N) : 2^(A*i) ≤ f i ∧ (0 < i → 2^(A*i) < f i) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have b := (Nat.mul_le_mul_left (2^A) (ih (by omega)).1).trans_lt (h i l)
      rw [Nat.mul_succ,Nat.add_comm,pow_add]
      exact ⟨b.le,fun _ => b⟩
  exact (g N le_rfl).2 p |>.not_ge stop

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Elementary sizes for the displacement argument. The number of digits times the logarithm of their range exceeds the original packing cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

def digitRank (t e : ℕ) : ℕ := t^(2*e-10)
def digitBase (t e : ℕ) : ℕ := 2^(t^((587400-2*e)+21))

theorem digit_overflow (big : 6000001 ≤ t) (u : 287395 ≤ e) (v : e ≤ 300001) :
    2^(t^587404) < digitBase t e ^ digitRank t e := by
  rw [digitBase,digitRank,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

theorem radix_product (big : 6000001 ≤ t) {a b c : ℕ} (p : a < c) (q : b < c) :
    tower t a * tower t b ≤ tower t c := by
  unfold tower
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (power_add (by omega) p q)

theorem digit_count (big : 6000001 ≤ t) (v : e ≤ 300001) :
    (↑(digitRank t e * digitBase t e):ℝ) ≤ tower t ((587400-2*e)+22) := by
  rw [digitRank,digitBase,Nat.cast_mul,Nat.cast_pow (2:ℕ),Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (polynomial_le_tower big (by omega) 3 (by decide))
    (by positivity)).trans (radix_product big (by omega) (by omega : ((587400-2*e)+21) < ((587400-2*e)+22)))

theorem digit_dimensions (big : 6000001 ≤ t) {d k : ℕ}
    (scale : BlockScale t d e) (rk : k ≤ t^(splitSize t d)) :
    4*k+8+8*t^(e-2) ≤ d ∧ 2*digitRank t e ≤ (t^(e-2))^2 := by
  have tp : 0 < t := by omega
  have a := scale.lo
  have b := scale.remaining
  have z : 1 ≤ t^(e-2) := one_le_pow₀ (by omega)
  have m := rk.trans (Nat.pow_le_pow_right tp (by omega : (splitSize t d) ≤ (e-2)))
  constructor
  · refine le_trans (by omega : 4*k+8+8*t^(e-2) ≤ 20*t^(e-2)) ?_
    refine (Nat.mul_le_mul_right _ (by omega : 20 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans scale.lower
  rw [← pow_mul,digitRank]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp (by omega)

theorem digit_precision (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 300001) :
    d^8 * (tower t 20610)⁻¹ ≤ ((tower t 5)⁻¹)^2 := by
  have v : d ≤ tower t 4 := dim.trans (polynomial_le_tower big (by decide) 4 (by decide))
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul (pow_le_pow_left₀ p v 8) le_rfl (pow_nonneg (tower_pos _ _).le _) (pow_nonneg (tower_pos _ _).le _)).trans
    ((mul_le_mul (tower_raise big (by decide : 4 < 6) (by omega))
      (tower_raise big (by decide : 5 < 6) (by omega)) (pow_nonneg (tower_pos _ _).le _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Parameters of the first, short interval and the rank of its exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t d e n j i k m l r M L H a : ℕ}

def arcLength (t : ℕ) : ℕ := 2^(t^20161)
def arcThreshold (t e : ℕ) := invPower t ((e-((Rotations.Interval.Pilot.splitAt e)+10))/2)
theorem arcLength_pos (t : ℕ) : 0 < arcLength t := pow_pos (by decide) _

theorem arcLength_cast (t : ℕ) : (arcLength t:ℝ) = tower t 20161 := by
  rw [arcLength,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem arcThreshold_pos (big : 6000001 ≤ t) (e : ℕ) : 0 < arcThreshold t e :=
  invPower_pos big _

theorem arcThreshold_small (big : 6000001 ≤ t) (lo : 287395 ≤ e) :
    arcThreshold t e ≤ 1/100 :=
  (invPower_tiny big (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega : 1 ≤ (e-((Rotations.Interval.Pilot.splitAt e)+10))/2)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply the scalar concentration and the filter with the same dimension parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 1500000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}

structure ArcScale (t e d : ℕ) : Prop where
  lo : 287395 ≤ e
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  max : d ≤ t^300001

def openingLength (t : ℕ) := t^12962
def openingPowers (t : ℕ) := t^12963
def openingTrace (t : ℕ) := invPower t 6316

def openDim (e : ℕ) := min 300001 (max 289549 (e+1))
def openIndex (e : ℕ) := max 1000 ((openDim e + 849 - 287399)/3)
def openPrice (e v : ℕ) := openIndex e + 286999 - 2*v
def openGain (e v : ℕ) := 2*v + 5 - openIndex e
def openStart (e : ℕ) := 2*openIndex e+16

theorem openIndex_range (e : ℕ) : 1000 ≤ openIndex e ∧ openIndex e ≤ 4483 := by
  unfold openIndex openDim
  omega

theorem openStart_range (e : ℕ) : openStart e ≤ 8982 ∧
    (287395 ≤ e → ((Rotations.Interval.Pilot.splitAt e)+10)+openStart e ≤ e) := by
  unfold openStart openIndex openDim Rotations.Interval.Pilot.splitAt
  split <;> omega

def startRadius (t : ℕ) := (tower t 39)⁻¹
def openingLimit (t : ℕ) := invPower t 1002

abbrev NoStart (t e : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (openIndex e+2))

abbrev SafePair (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) (V : Rot E) :=
  EarlyOrbit D J (arcLength t) (openingPowers t) V

abbrev SafeFamily (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) :=
  EarlyFamily D J (arcLength t) (openingPowers t) S R

theorem two_openingLength (big : 6000001 ≤ t) :
    2*openingLength t ≤ openingPowers t := by
  rw [openingLength,openingPowers,pow_succ' t 12962]
  exact Nat.mul_le_mul_right _ (by omega)

theorem openingLength_pos (big : 6000001 ≤ t) : 0 < openingLength t :=
  pow_pos (by omega) _

theorem openingPowers_two (big : 6000001 ≤ t) : 2 ≤ openingPowers t := by
  have := openingLength_pos big
  exact (show 2 ≤ 2*openingLength t by omega).trans (two_openingLength big)

theorem ArcScale.large (scale : ArcScale t e d) (big : 6000001 ≤ t) : 1024 ≤ d := by
  have a := scale.lo
  exact (le_trans (by omega : 1024 ≤ t) (Nat.le_self_pow (by omega : e ≠ 0) _)).trans scale.lower

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The adaptive singular value cutoff for the early interval. -/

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
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 1500000

omit [FiniteDimensional ℝ E] in
theorem opening_size (lo : 1002 ≤ v) (hi : v ≤ 6316) (big : 6000001 ≤ t) (h : finrank ℝ E ≤ t^(openDim e)) :
    2*dR E^2 / power t (2*v-316) ≤ (↑(finrank ℝ E*t^(openDim e+317-2*v):ℕ):ℝ)*(1/2)^2 := by
  have low : 289549 ≤ openDim e := by unfold openDim; omega
  have r : dR E ≤ power t (openDim e) := Nat.cast_le.mpr h
  have w : 8*power t (openDim e) ≤ power t (openDim e+317-2*v)*power t (2*v-316) := by
    rw [power_mul]
    exact power_gain big (by omega) (by norm_num)
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul]
  change _ ≤ (dR E*power t (openDim e+317-2*v))*(1/2)^2*power t (2*v-316)
  have a := (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 8)).trans w
  linarith only [mul_le_mul_of_nonneg_right a (dR_nonneg E)]

variable [Nontrivial E]

theorem OpeningWord.cut (w : OpeningWord t v J W) (big : 6000001 ≤ t)
    (h : finrank ℝ E ≤ t^(openDim e)) :
    ∃ P : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ P ≤ finrank ℝ E*t^(openDim e+317-2*v) ∧
      ‖adAverage W (balancedLength t v) * Pᗮ.starProjection‖ ≤ 1/2 :=
  small_singular (by norm_num : (0:ℝ) < 1/2)
    ((w.ad_mass big).trans (opening_size w.lo w.hi big h))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large trace either starts an interval of power cancellation or forces a resonance visible to one of the low-degree filters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 1200000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
def RawOpening (t : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop :=
  openingTrace t ≤ |tau (op W)| ∧
  ∀ i, 0 < i → i ≤ openingLength t → bias J (W^i) ≤ openingLimit t

omit [FiniteDimensional ℝ E] in
theorem SafePair.first (p : SafePair t D J V)
    (q : ℕ) (hq : q ≤ openingPowers t) : V^q ∈ D :=
  p.powers q (hq.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (arcLength_pos t))))

theorem SafePair.start_or_high (p : SafePair t D J V) (big : 6000001 ≤ t)
    (b : NoStart t e D J) (tr : openingTrace t ≤ |tau (op V)|) :
    RawOpening t J V ∨ ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q) := by
  by_cases high : ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q)
  · exact Or.inr high
  have low (q : ℕ) (a : 0 < q) (z : q ≤ openingPowers t) :
      bias J (V^q) ≤ 1/100 :=
    le_of_not_gt (fun bad => high ⟨q,mem_Icc.mpr ⟨a,z⟩,bad⟩)
  refine Or.inl ⟨tr,?_⟩
  intro i ip hi
  have u := two_openingLength big
  have v : i ≤ openingPowers t := by omega
  apply le_trans _ (invPower_mono big (show 1002 ≤ openIndex e+2 by have := openIndex_range e; omega))
  apply b.low (p.first i v) (low i ip v)
  rw [← pow_mul]
  exact low _ (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose a common orthonormal eigenbasis. Zero joint eigenspaces contribute no indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

theorem common_axes (a : X.toLinearMap.IsSymmetric) (b : Y.toLinearMap.IsSymmetric)
    (c : Commute X Y) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (r s : Fin (finrank ℝ E) → ℝ),
      Diagonal d X r ∧ Diagonal d Y s := by
  let V := fun i : ℝ × ℝ =>
    Module.End.eigenspace X.toLinearMap i.2 ⊓ Module.End.eigenspace Y.toLinearMap i.1
  have comm : Commute X.toLinearMap Y.toLinearMap := by
    ext x
    change (X*Y) x = (Y*X) x
    rw [c.eq]
  have h : DirectSum.IsInternal V := a.directSum_isInternal_of_commute b comm
  have o := a.orthogonalFamily_eigenspace_inf_eigenspace b
  let A := Σ i, Fin (finrank ℝ (V i))
  let e := fun i => stdOrthonormalBasis ℝ (V i)
  let w : Basis A ℝ E := h.collectedBasis (fun i => (e i).toBasis)
  let : Fintype A := FiniteDimensional.fintypeBasisIndex w
  have u : Orthonormal ℝ w := by
    exact h.collectedBasis_orthonormal o (fun i => by simp)
  let d := w.toOrthonormalBasis u
  let φ : A ≃ Fin (finrank ℝ E) := Fintype.equivFinOfCardEq (finrank_eq_card_basis w).symm
  have p (i : Fin (finrank ℝ E)) : d.reindex φ i ∈ V (φ.symm i).1 := by
    simp only [d,OrthonormalBasis.coe_reindex,Function.comp_apply]
    simp [w,h.collectedBasis_coe]
  refine ⟨d.reindex φ,fun i => (φ.symm i).1.2,fun i => (φ.symm i).1.1,
    ⟨a,fun i => Module.End.mem_eigenspace_iff.mp (p i).1⟩,
    ⟨b,fun i => Module.End.mem_eigenspace_iff.mp (p i).2⟩⟩

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For a commuting complex structure the sine and cosine operators are commuting real symmetric maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

def sine (J : E →L[ℝ] E) (V : Rot E) := J * (cosOp V - op V)

omit [FiniteDimensional ℝ E] in
theorem comm_inv (a : Commute J (op V)) : Commute J (op V⁻¹) := by
  have w : op V * op V⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have y : op V⁻¹ * op V = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  change J*op V⁻¹ = op V⁻¹*J
  calc
    _ = op V⁻¹*(op V*J)*op V⁻¹ := by rw [← mul_assoc,y,one_mul]
    _ = _ := by rw [← a.eq,mul_assoc,mul_assoc,w,mul_one]

omit [FiniteDimensional ℝ E] in
theorem comm_cos (a : Commute J (op V)) : Commute J (cosOp V) :=
  (a.add_right (comm_inv a)).smul_right _

omit [FiniteDimensional ℝ E] in
theorem comm_sine (a : Commute J (op V)) : Commute (cosOp V) (sine J V) :=
  (comm_cos a).symm.mul_right ((Commute.refl _).sub_right (comm_cos (Commute.refl _)).symm)

theorem sine_symm (j : Imaginary J) (a : Commute J (op V)) :
    (sine J V).toLinearMap.IsSymmetric := by
  have c : adjoint (cosOp V) = cosOp V := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op V⁻¹+op V⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  have e : adjoint (sine J V) = sine J V := by
    have b : cosOp V - op V⁻¹ = -(cosOp V-op V) := by
      unfold cosOp
      module
    rw [sine,transpose_mul,map_sub,c,show adjoint (op V) = op V⁻¹ from counit V,j.skew,b,neg_mul_neg]
    exact ((comm_cos a).sub_right a).symm.eq
  intro x y
  change ⟪sine J V x,y⟫ = ⟪x,sine J V y⟫
  rw [← adjoint_inner_left,e]

theorem restore (j : Imaginary J) (V : Rot E) : cosOp V + J*sine J V = op V := by
  rw [sine,← mul_assoc,j.square,neg_one_mul]
  abel

theorem phase_axes (j : Imaginary J) (a : Commute J (op V)) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (w : Fin (finrank ℝ E) → ℂ),
      ∀ i, op V (d i) = scaleMatrix J (w i) (d i) := by
  obtain ⟨d,r,s,e,f⟩ := common_axes (cosOp_symm V) (sine_symm j a) (comm_sine a)
  refine ⟨d,fun i => ⟨r i,s i⟩,?_⟩
  intro i
  rw [← restore j V,add_apply,mul_apply_eq_comp,e.eval,f.eval,map_smul,scaleMatrix,add_apply,
    smul_apply,smul_apply,one_apply_eq_self]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Coordinates in a complex eigendirection and its orthogonal partner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

theorem orthogonal (j : Imaginary J) (x : E) : ⟪J x,x⟫ = 0 := by
  have h := adjoint_inner_left J x x
  rw [j.skew,neg_apply,inner_neg_left,real_inner_comm (J x)] at h
  linarith

theorem first_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,x⟫ = z.re := by
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,orthogonal j,real_inner_self_eq_norm_sq,u]
  ring

theorem second_axis (j : Imaginary J) (u : ‖x‖ = 1) (z : ℂ) :
    ⟪scaleMatrix J z x,J x⟫ = z.im := by
  have d : ⟪J x,J x⟫ = 1 := by
    rw [← adjoint_inner_left]
    change ⟪(adjoint J*J) x,x⟫ = _
    rw [j.gram,one_apply_eq_self,real_inner_self_eq_norm_sq,u,one_pow]
  rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,d,real_inner_comm (J x),orthogonal j]
  ring

theorem complex_unit (j : Imaginary J) (u : ‖x‖ = 1) (e : op V x = scaleMatrix J z x) :
    ‖z‖ = 1 := by
  have d : ⟪scaleMatrix J z x,scaleMatrix J z x⟫ = 1 := by
    rw [← e,real_inner_self_eq_norm_sq,op_apply,V.norm_map,u,one_pow]
  have h : scaleMatrix J z x = z.re • x + z.im • J x := by
    rw [scaleMatrix,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  conv_lhs at d => rhs; rw [h]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    first_axis j u,second_axis j u] at d
  have e2 : ‖z‖^2 = 1 := by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,d]
  nlinarith only [e2,norm_nonneg z]

theorem complex_power (s : ScalarList J K) (nj : J ≠ 0) (a : Commute J (op V))
    (e : op V x = scaleMatrix J z x) (l : ℕ) :
    op (V^l) x = scaleMatrix J (z^l) x := by
  rw [map_pow,scale_nat s (fun h => (nj h).elim)]
  induction l with
  | zero => rw [pow_zero,pow_zero]
  | succ l ih =>
    rw [pow_succ',pow_succ,mul_apply_eq_comp,ih]
    change (op V * scaleMatrix J z ^ l) x = _
    rw [((scale_central a z).symm.pow_right l).eq,
      mul_apply_eq_comp,mul_apply_eq_comp,e]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Geometric sums and powering estimates on the unit circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {H : ℕ}

theorem self (u : ‖x‖ = 1) : x*conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one]

theorem shift (u : ‖y‖ = 1) (x : ℂ) : ‖x*conj y - 1‖ = ‖x - y‖ := by
  calc
    _ = ‖(x-y)*conj y‖ := by rw [sub_mul,self u]
    _ = _ := by rw [norm_mul,Complex.norm_conj,u,mul_one]

theorem unit_mul (a : ‖x‖ = 1) (b : ‖y‖ = 1) : ‖x * conj y‖ = 1 := by
  rw [norm_mul,Complex.norm_conj,a,b,one_mul]

theorem powers_lip (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y^n*x) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) a).trans ih
    rw [← mul_sub,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)

theorem sum_bound (a : ‖x‖ = 1) (H : ℕ) :
    ‖∑ i ∈ range H, x^i‖ * ‖x-1‖ ≤ 2 := by
  rw [← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,a,one_pow,norm_one]
  norm_num

theorem sum_lower (a : ‖x‖ = 1) (close : (H : ℝ)*‖x-1‖ ≤ 1/2) :
    (H : ℝ)/2 ≤ ‖∑ i ∈ range H, x^i‖ := by
  have h : ‖(∑ i ∈ range H, x^i) - ∑ _i ∈ range H, (1:ℂ)‖ ≤
      ∑ _i ∈ range H, (1:ℝ)/2 := by
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ ?_
    intro i hi
    have u := powers_lip a.le (norm_one (α := ℂ)).le i
    rw [one_pow] at u
    exact u.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (mem_range.mp hi).le) (norm_nonneg _)).trans close)
  rw [norm_sub_rev,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have g := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_natCast] at g
  linarith only [g]

theorem invert_power (a : ‖x‖ = 1) (b : ‖y‖ = 1) (p : 0 < H)
    (close : (H : ℝ)*‖x-y‖ ≤ 1/2) : ‖x-y‖ ≤ 2*‖x^H-y^H‖ := by
  have t : (1:ℝ) ≤ H := by exact_mod_cast p
  let z := x * conj y
  have u : (H : ℝ)*‖z-1‖ ≤ 1/2 := by unfold z; rw [shift b]; exact close
  have e := mul_le_mul_of_nonneg_right (sum_lower (unit_mul a b) u) (norm_nonneg (z-1))
  rw [← norm_mul,geom_sum_mul] at e
  unfold z at e
  rw [shift b,mul_pow,← map_pow,shift (by rw [norm_pow,b,one_pow])] at e
  nlinarith only [e,t,norm_nonneg (x-y)]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Normalized geometric sums are bounded and Lipschitz. Products preserve the bounds with an additive loss in the Lipschitz constant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {L : ℕ} {C : Type}

def axis (L : ℕ) (x : ℂ) := (L:ℂ)⁻¹ * ∑ i ∈ range L, x^i

theorem axis_one (lp : 0 < L) : axis L 1 = 1 := by
  simp [axis,ne_of_gt lp]

theorem axis_bound (lp : 0 < L) (a : ‖x‖ = 1) : ‖axis L x‖ ≤ 1 := by
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,a]

theorem axis_small (lp : 0 < L) (a : ‖x‖ = 1) (d : 4 ≤ (L:ℝ)*‖x-1‖) :
    ‖axis L x‖ ≤ 1/2 := by
  have p : 0 < ‖x-1‖ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) d)
    (by positivity)
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ p
  linarith only [sum_bound a L,d]

theorem axis_lip (lp : 0 < L) (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    ‖axis L x - axis L y‖ ≤ L*‖x-y‖ := by
  rw [axis,axis,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have e (i : ℕ) (h : i ∈ range L) : ‖x^i-y^i‖ ≤ L*‖x-y‖ :=
    (powers_lip a.le b.le i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp h).le) (norm_nonneg _))
  exact (sum_le_sum e).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem product_bound (f : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (s : Finset C) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => a i)

theorem product_lip (f g : C → ℂ) (a : ∀ i, ‖f i‖ ≤ 1) (b : ∀ i, ‖g i‖ ≤ 1)
    {d : ℝ} (h : ∀ i, ‖f i-g i‖ ≤ d) (s : Finset C) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card*d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans
      (add_le_add ?_ ?_)
    · rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (a i)).trans ih
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (product_bound _ b _)).trans (h i)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
