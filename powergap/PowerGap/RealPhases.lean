/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseList

/-! Without a complex structure each cosine is represented by a conjugate pair. No choice of eigenvalue labels is required to vary continuously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

def phase (x : ℝ) : ℂ := ⟨x,Real.sqrt (1-x^2)⟩

theorem phase_unit {x : ℝ} (h : |x| ≤ 1) : ‖phase x‖ = 1 := by
  have e : (phase x).re^2 + (phase x).im^2 = 1 := by
    change x^2 + Real.sqrt (1-x^2)^2 = 1
    rw [Real.sq_sqrt (by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2])]
    ring
  have a : ‖phase x‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq,e]
  nlinarith only [a,norm_nonneg (phase x)]

theorem add_bar (z : ℂ) : z + conj z = 2 * (z.re:ℂ) := by
  apply Complex.ext <;> simp
  ring

theorem power_re (u : ‖z‖ = 1) (k : ℕ) : (z^k).re = turnCos k z.re := by
  induction k using Nat.twoStepInduction with
  | zero => simp [turnCos]
  | one => simp [turnCos]
  | more k a b =>
    have g : z^(k+2) = 2 * (z.re:ℂ)*z^(k+1) - z^k := by
      rw [← add_bar,add_mul,← pow_succ',pow_succ' z k,← mul_assoc (conj z),
        mul_comm (conj z),self u,one_mul,add_sub_cancel_right]
    rw [g,turnCos,Complex.sub_re,Complex.mul_re]
    simp [a,b]

theorem cos_inner (V : Rot E) (x : E) : ⟪cosOp V x,x⟫ = ⟪op V x,x⟫ := by
  rw [cosOp,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    show op V⁻¹ = adjoint (op V) from (counit V).symm,adjoint_inner_left,
    real_inner_comm (op V x)]
  ring

variable [Nontrivial E]

theorem real_list (V : Rot E) : ∃ z, Phases 0 V z := by
  obtain ⟨d,r,h⟩ := exists_diagonal (cosOp_symm V)
  let w := fun i => phase (r i)
  have u (i) : ‖w i‖ = 1 := phase_unit (cosOp_unit h i)
  refine ⟨fun b => if b.2 then w b.1 else conj (w b.1),?_,?_⟩
  · intro b
    split_ifs <;> simp [u]
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  apply sum_congr rfl
  intro i _
  have e : ⟪op (V^k) (d i),d i⟫ = turnCos k (w i).re := by
    rw [← cos_inner,cosOp_eval h,real_inner_smul_left,real_inner_self_eq_norm_sq,
      d.orthonormal.1 i,one_pow,mul_one]
    rfl
  rw [e,← power_re (u i)]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    ← map_pow,add_bar,zero_apply,inner_zero_right]
  rfl

theorem phase_list (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ z, Phases J V z := by
  by_cases nj : J = 0
  · subst J; exact real_list _
  exact imaginary_list s a nj

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
