/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideWords
public import PowerGap.AlphabetSpread
public import PowerGap.AscentPrecision
public import PowerGap.BlockScale

/-! A packing at inverse hundredth power resolution, with the same leading exponent in the logarithm of its cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem all_scales (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {a b : ℕ} (size : t^b ≤ finrank ℝ E) (fit : ((splitSize t (finrank ℝ E))+100)+(a+a)<b) :
    Mixes law (invPower t a) := by
  have dim : power t b ≤ dR E := by unfold power dR; exact_mod_cast size
  have rank : dR Q ≤ power t ((splitSize t (finrank ℝ E))+100) := by
    refine le_trans ?_ (power_mono big (by omega : (splitSize t (finrank ℝ E)) ≤ ((splitSize t (finrank ℝ E))+100)))
    unfold power dR; exact_mod_cast d.rank
  apply mixes_of_design p d
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ ((power_pos big _).trans_le dim) (power_pos big _),one_mul]
  have a : 64*(dR Q+1) ≤ 128*power t ((splitSize t (finrank ℝ E))+100) := by linarith only [rank,power_one big ((splitSize t (finrank ℝ E))+100)]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans dim

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
