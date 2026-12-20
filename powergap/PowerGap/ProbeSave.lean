/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeSeed

/-! A word making the squared norm of the remaining test contract by a fixed factor. -/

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

variable [Nontrivial E]

omit [DecidableEq (Rot E)] [Nontrivial E] in
theorem probe_inner_close (F A B : E →L[ℝ] E)
    (x : a < ⟪vec F,vec (F*A)⟫) (y : a < ⟪vec F,vec (F*B)⟫) :
    a < ⟪vec F,vec (F*blend A B)⟫ := by
  rw [blend,mul_smul_comm,mul_add,vec_smul,vec_add]
  erw [real_inner_smul_right (vec F) _ ((1:ℝ)/2),inner_add_right]
  linarith only [x,y]

omit [DecidableEq (Rot E)] [Nontrivial E] in
theorem probe_inner_bound (F B : E →L[ℝ] E) (h : ‖F*B‖ ≤ a) :
    ⟪vec F,vec (F*B)⟫ ≤ (‖vec F‖^2+finrank ℝ E*a^2)/2 := by
  have v := (vec_bound (F*B)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))
  have b := sq_nonneg ‖vec F-vec (F*B)‖
  rw [norm_sub_sq_real] at b
  linarith only [b,v]

theorem probe_save (F : E →L[ℝ] E) (C : Finset (Rot E)) (pos : 0 ≤ δ)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (kill : ∀ B : E →L[ℝ] E, (∀ V ∈ C, ‖op V*B-B‖ ≤ δ) → ‖F*B‖ ≤ a) :
    ∃ k ≤ m, ∃ V ∈ C^k, 4*‖vec (blend F (F*op V))‖^2 ≤ 3*‖vec F‖^2+finrank ℝ E*a^2 := by
  by_contra! bad
  let P := fun B : E →L[ℝ] E =>
    (‖vec F‖^2+finrank ℝ E*a^2)/2 < ⟪vec F,vec (F*B)⟫
  have small : ∀ k ≤ m, ∀ V ∈ C^k, P (op V) := by
    intro k le V v
    have h := bad k le V v
    unfold P
    have eq : ‖vec (F*op V)‖^2 = ‖vec F‖^2 := by rw [vec_scale,vec_scale,frame_right]
    rw [blend,vec_smul,vec_add,norm_smul,Real.norm_of_nonneg (by norm_num),
      mul_pow,norm_add_sq_real,eq] at h
    linarith only [h]
  obtain ⟨B,p,b⟩ := probe_blend pos many P (probe_inner_close F) small
  exact p.not_ge (probe_inner_bound F B (kill B b))

end Sketch
end BGT.Gap.Power.Rotations
