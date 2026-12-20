/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewProduct
public import PowerGap.MeanSquare

/-! Gain a square-root dimension in the weighted derivative term by summing the trace insertions. -/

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

theorem loop_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c^2 ≤ dR E) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 1164770)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  choose g h e using skew_rule b big dim a s p x z y small
  refine collect_double b law _ g e ?_
  intro U
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j U).trans ?_
  simp only [← mul_sum]
  have dp := dR_pos (E := E)
  exact mul_le_mul_of_nonneg_left (skew_mass b cp fit y (alt_small x (spun_small z U) k))
    (by positivity)

theorem collected_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (cp : 0 < c)
    (hδ : δ ≤ d⁻¹*d⁻¹*c⁻¹) (k : ℕ) :
    2*(8*d*δ + 8*d⁻¹*((k+1:ℝ)*(k+2)*16*d⁻¹*(d/c))) +
      ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹)))^2 ≤
        1024*(k+1:ℝ)^2*(squareRank r d+c⁻¹)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 8*d)) le_rfl)
      (by norm_num : (0:ℝ) ≤ 2)) le_rfl) ?_
  unfold squareRank
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem collected_stride (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cp : 0 < c) (fit : c ≤ dR E) :
    (tower t 1164770)⁻¹ ≤ (dR E)⁻¹ * (dR E)⁻¹ * c⁻¹ := by
  rw [← mul_inv,← mul_inv]
  apply inv_anti₀ (by have := dR_pos (E := E); positivity)
  have d := strong_dim big dim 4 (by decide)
  refine le_trans ?_ (tower_raise big (by decide : 4 < 1164770) (by omega : 3 ≤ t))
  rw [show 3 = 2+1 by decide,pow_succ,sq]
  have e := dR_pos (E := E)
  exact mul_le_mul (mul_le_mul d d e.le (e.le.trans d)) (fit.trans d) cp.le
    (mul_nonneg (e.le.trans d) (e.le.trans d))

end Sketch
end BGT.Gap.Power.Rotations
