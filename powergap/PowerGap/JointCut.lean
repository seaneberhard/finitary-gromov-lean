/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EdgeMass
public import PowerGap.SparseAd
public import PowerGap.FieldColumn

/-! The fine cut after imposing the conjugacy equation costs dimension times exceptional rank divided by the number of powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

set_option exponentiation.threshold 1200000

theorem edge_size (big : 600001 ≤ t) (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (rk : finrank ℝ Q ≤ t^160950) :
    4*dR (forbidden J K Q)*dR E/power t (powerLength t (finrank ℝ E)) ≤
      (↑(finrank ℝ E * t^(edgeOrder t (finrank ℝ E)):ℕ):ℝ)*(1/2)^2 := by
  have r : dR (forbidden J K Q) ≤ 4*power t 160950 := by
    have a := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rk)
    unfold dR power
    exact_mod_cast a
  have w : 64*power t 160950 ≤ power t (edgeOrder t (finrank ℝ E))*power t (powerLength t (finrank ℝ E)) := by
    rw [power_mul]
    exact power_gain big (by unfold edgeOrder; have := powerLength_hi t (finrank ℝ E); omega) (by norm_num)
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul]
  change _ ≤ (dR E*power t (edgeOrder t (finrank ℝ E)))*(1/2)^2*power t (powerLength t (finrank ℝ E))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r
    (by norm_num : (0:ℝ) ≤ 4)) (dR_nonneg E)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right w (dR_nonneg E)]

theorem ShortTail.joint_cut [Nontrivial E] (big : 600001 ≤ t)
    (h : ShortTail (t^(powerLength t (finrank ℝ E))) J W) (K : E →L[ℝ] E) (rk : finrank ℝ Q ≤ t^160950) :
    ∃ H : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ H ≤ finrank ℝ E * t^(edgeOrder t (finrank ℝ E)) ∧
      ‖edges (forbidden J K Q) * adAverage W (t^(powerLength t (finrank ℝ E))) * Hᗮ.starProjection‖ ≤ 1/2 :=
  small_singular (by norm_num : (0:ℝ) < 1/2)
    ((h.edge_bound (pow_pos (by omega : 0 < t) _) _).trans (edge_size big Q J K rk))

end Sketch
end BGT.Gap.Power.Rotations
