/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalNorm
public import PowerGap.DiagonalSlice

/-! The unnormalized partial trace costs at most two powers of the dimension in squared error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

theorem DiagonalLift.contract_error (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T H : E ⊗[ℝ] Tail (f.inc i) D) (G : E ⊗[ℝ] Tail i D)
    (eq : ∀ x, entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * f.contract q (entries b (f.inc i) H) x) :
    energy (fun x => shadow q (f.contract q (entries b (f.inc i) T)) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x) ≤
      (Fintype.card D:ℝ)^2 * ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  let z x a := mask q x * entries b (f.inc i) (T-H) (f.fill a x)
  have e (x : I → D) : shadow q (f.contract q (entries b (f.inc i) T)) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x = ∑ a ∈ qᶜ, z x a := by
    simp only [eq,shadow,contract,z,entries_sub,← sum_sub_distrib,← mul_sum,← mul_sub]
  have u (x : I → D) : (∑ a ∈ qᶜ, z x a)^2 ≤ (qᶜ.card:ℝ)*∑ a ∈ qᶜ, z x a^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq qᶜ (fun _ => (1:ℝ)) (z x)
  simp only [energy,e]
  refine (sum_le_sum (fun x _ => u x)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => f.slice_error h (T-H) a))
    (by positivity : 0 ≤ (qᶜ.card:ℝ))).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast card_le_univ qᶜ) _) (sq_nonneg _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
