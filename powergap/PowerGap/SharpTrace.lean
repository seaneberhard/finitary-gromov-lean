/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CollectedLoop

/-! Bound the loop error by the sum of a rank contribution and a term saving a factor c. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem sharp_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (fun U => (loopSum (units4 J K) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let e := stdOrthonormalBasis ℝ E
  have q := zero_lt_one.trans_le cp
  have l := loop_collected e big dim a s h x z y small q fit
  have u := square_comparison
    (fun U => fullDiff_bound e (units4_bound s) h y x (spun_small z U) k) l
  have g := (le_self_pow₀ cp (by decide : 2 ≠ 0)).trans fit
  exact u.trans (collected_budget dR_pos (dR_nonneg _) q (collected_stride big dim q g) k)

theorem rank_discount {i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j+s < i) :
    squareRank r d ≤ (power t s)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,← one_div,div_le_div_iff₀ p (power_pos big _),one_mul]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul] at u
  refine le_trans ?_ (u.trans dim)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 4))
      (power_pos big s).le).trans_eq ?_
  ring

end Sketch
end BGT.Gap.Power.Rotations
