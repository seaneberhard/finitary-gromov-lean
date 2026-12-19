/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EdgePairs
public import PowerGap.JointCut

/-! The two singular value cutoffs for the early interval. The edge projection will be used at the finer resolution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

set_option exponentiation.threshold 1200000

theorem opening_edge_size (lo : 22970 ≤ v) (hi : v ≤ 34215) (big : 600001 ≤ t) (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (rk : finrank ℝ Q ≤ t^160950) :
    4*dR (forbidden J K Q)*dR E/power t (v-103) ≤
      (↑(finrank ℝ E * t^(161057-v):ℕ):ℝ)*(1/2)^2 := by
  have r : dR (forbidden J K Q) ≤ 4*power t 160950 := by
    have a := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rk)
    unfold dR power
    exact_mod_cast a
  have w : 64*power t 160950 ≤ power t (161057-v)*power t (v-103) := by
    rw [power_mul]
    exact power_gain big (by omega) (by norm_num)
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul]
  change _ ≤ (dR E*power t (161057-v))*(1/2)^2*power t (v-103)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r
    (by norm_num : (0:ℝ) ≤ 4)) (dR_nonneg E)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right w (dR_nonneg E)]

omit [FiniteDimensional ℝ E] in
theorem opening_size (lo : 22970 ≤ v) (hi : v ≤ 34215) (big : 600001 ≤ t) (h : finrank ℝ E ≤ t^300000) :
    2*dR E^2 / power t (2*v-206) ≤ (↑(finrank ℝ E*t^(300207-2*v):ℕ):ℝ)*(1/2)^2 := by
  have r : dR E ≤ power t 300000 := Nat.cast_le.mpr h
  have w : 8*power t 300000 ≤ power t (300207-2*v)*power t (2*v-206) := by
    rw [power_mul]
    exact power_gain big (by omega) (by norm_num)
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul]
  change _ ≤ (dR E*power t (300207-2*v))*(1/2)^2*power t (2*v-206)
  have a := (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 8)).trans w
  linarith only [mul_le_mul_of_nonneg_right a (dR_nonneg E)]

variable [Nontrivial E]

theorem OpeningWord.cut (w : OpeningWord t v J W) (big : 600001 ≤ t)
    (h : finrank ℝ E ≤ t^300000) :
    ∃ P : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ P ≤ finrank ℝ E*t^(300207-2*v) ∧
      ‖adAverage W (balancedLength t v) * Pᗮ.starProjection‖ ≤ 1/2 :=
  small_singular (by norm_num : (0:ℝ) < 1/2)
    ((w.ad_mass big).trans (opening_size w.lo w.hi big h))

theorem OpeningWord.edges_cut (w : OpeningWord t v J W) (big : 600001 ≤ t)
    (K : E →L[ℝ] E) (rk : finrank ℝ Q ≤ t^160950) :
    ∃ H : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ H ≤ finrank ℝ E*t^(161057-v) ∧
      ‖edges (forbidden J K Q) * adAverage W (balancedLength t v) * Hᗮ.starProjection‖ ≤ 1/2 :=
  small_singular (by norm_num : (0:ℝ) < 1/2)
    ((w.edge_gain big _).trans (opening_edge_size w.lo w.hi big Q J K rk))

end Sketch
end BGT.Gap.Power.Rotations
