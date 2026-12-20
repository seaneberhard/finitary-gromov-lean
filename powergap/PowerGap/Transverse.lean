/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TruncatedAxis

/-! Transverse residuals against a clipped direction are contractions, commute with rotations and vary Lipschitzly. The radial inner product is controlled by the discrepancy of the squared radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

def away (z x : F) := x - ⟪x,z⟫ • z

theorem away_bound (p : ‖z‖ ≤ 1) (x : F) : ‖away z x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [away,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  linarith only [mul_le_of_le_one_right (sq_nonneg ⟪x,z⟫)
    (pow_le_one₀ (norm_nonneg z) p (n := 2)),sq_nonneg ⟪x,z⟫]

theorem away_lipschitz (p : ‖z‖ ≤ 1) (x y : F) :
    ‖away z x-away z y‖ ≤ ‖x-y‖ := by
  convert away_bound p (x-y) using 2
  rw [away,away,away,inner_sub_left,sub_smul]
  abel

theorem away_rot (z x : F) (V : Rot F) : away (V z) (V x) = V (away z x) := by
  rw [away,away,V.inner_map_map,map_sub,map_smul]

theorem away_axis (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (u : ‖y‖ ≤ 1) :
    ‖away z y-away w y‖ ≤ 2*‖z-w‖ := by
  have h : away z y-away w y = ⟪y,w-z⟫ • w + ⟪y,z⟫ • (w-z) := by
    rw [away,away,inner_sub_right,sub_smul,smul_sub]
    abel
  rw [h,norm_sub_rev z,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,real_inner_comm (w-z) y]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) q).trans (inner_estimate _ u))
    (mul_le_of_le_one_left (norm_nonneg _) ((inner_estimate _ p).trans u))

theorem away_move (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (u : ‖y‖ ≤ 1) (x : F) :
    ‖away z x-away w y‖ ≤ ‖x-y‖+2*‖z-w‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (away z y) _).trans
    (add_le_add (away_lipschitz p x y) (away_axis p q u))

theorem away_inner (p : 0 < r) (u : ‖x‖ ≤ 1) (g : F) :
    r * |⟪away (radial r g) x,g⟫| ≤ |‖g‖^2-r^2| := by
  rw [away,radial,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  rcases le_total r ‖g‖ with m|m
  · rw [max_eq_right m]
    have e : 0 < ‖g‖ := p.trans_le m
    have z : ‖g‖⁻¹*⟪x,g⟫ * (‖g‖⁻¹*‖g‖^2) = ⟪x,g⟫ := by field_simp
    rw [z,sub_self,abs_zero,mul_zero]
    exact abs_nonneg _
  · rw [max_eq_left m]
    nth_rw 1 [← abs_of_pos p]
    rw [← abs_mul]
    have e : |⟪x,g⟫| ≤ r := by rw [real_inner_comm]; exact (inner_estimate _ u).trans m
    calc
      _ = |(-⟪x,g⟫/r)*(‖g‖^2-r^2)| := by congr 1; field_simp; ring
      _ ≤ _ := by
        rw [abs_mul,abs_div,abs_neg,abs_of_pos p]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one p).mpr e)

end Sketch
end BGT.Gap.Power.Rotations
