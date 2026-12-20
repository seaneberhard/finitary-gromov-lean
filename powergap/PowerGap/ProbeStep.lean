/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeSave

/-! An additional word increases the approximation error by at most the error of the word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_step (p : ‖F‖ ≤ 2) (h : ‖op V*B-B‖ ≤ ε) :
    ‖blend F (F*op V)*B-F*B‖ ≤ ε := by
  have e : blend F (F*op V)*B-F*B = ((1:ℝ)/2) • (F * (op V*B-B)) := by
    rw [blend,smul_mul_assoc,add_mul,mul_assoc,mul_sub]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [(norm_mul_le F (op V*B-B)).trans
    (mul_le_mul p h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_apply (p : ‖F‖ ≤ 2) (h : ‖op V x-x‖ ≤ ε) :
    ‖blend F (F*op V) x-F x‖ ≤ ε := by
  have e : blend F (F*op V) x-F x = ((1:ℝ)/2) • F (op V x-x) := by
    rw [blend,smul_apply,add_apply,mul_apply_eq_comp,map_sub]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [(F.le_opNorm (op V x-x)).trans
    (mul_le_mul p h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]

theorem probe_energy {b d r z v : ℝ} (dl : 0 ≤ d) (tl : 0 ≤ b)
    (p : v ≤ r+d*b^2) (q : 4*z ≤ 3*v+d*b^2) (δ : ℝ) (ep : 0 ≤ δ) :
    z ≤ 3/4*r+d*(b+δ)^2 := by
  linarith only [p,q,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ tl (le_add_of_nonneg_right ep) 2) dl]

end Sketch
end BGT.Gap.Power.Rotations
