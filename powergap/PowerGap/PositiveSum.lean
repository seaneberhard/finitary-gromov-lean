/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Purity
public import PowerGap.Median

/-! Choose a unit eigenvector of the sum of positive operators. All estimates below are finite dimensional. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

def PosFamily (A : I → E →L[ℝ] E) (θ : ℝ) : Prop :=
  ∀ i, (A i).toLinearMap.IsSymmetric ∧ (∀ x, 0 ≤ ⟪A i x,x⟫) ∧
    ∀ x, ‖A i x‖^2 ≤ θ*⟪A i x,x⟫

omit [FiniteDimensional ℝ E] in
theorem PosFamily.symm (p : PosFamily A θ) : (∑ i, A i).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(∑ i, A i) x,y⟫ = ⟪x,(∑ i, A i) y⟫
  simp only [sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ => (p i).1 x y

omit [FiniteDimensional ℝ E] in
theorem PosFamily.energy (p : PosFamily A θ) (h : ‖x‖ = 1)
    (e : (∑ i, A i) x = c • x) : ∑ i, ‖A i x‖^2 ≤ θ*c := by
  have a := sum_le_sum (s := univ) (fun i _ => (p i).2.2 x)
  rwa [← mul_sum,← sum_inner,← sum_apply,e,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h,one_pow,mul_one] at a

theorem PosFamily.attain (p : PosFamily A θ) (high : c < ‖∑ i, A i‖) (cp : 0 ≤ c) :
    ∃ x, ‖x‖ = 1 ∧ (∑ i, A i) x = ‖∑ i, A i‖ • x := by
  let T := ∑ i, A i
  obtain ⟨b,a,z⟩ := exists_diagonal p.symm
  have pos (i) : 0 ≤ a i := by
    have g := sum_nonneg (s := univ) fun j _ => (p j).2.1 (b i)
    rwa [← sum_inner,← sum_apply,z.eval,real_inner_smul_left,
      real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one] at g
  have nonempty : (univ : Finset (Fin (finrank ℝ E))).Nonempty := by
    by_contra empty
    exact high.not_ge (signed_diagonal_bound b b _ a z.eval cp fun i =>
      False.elim (empty ⟨i,mem_univ i⟩))
  obtain ⟨i,_,mx⟩ := exists_max_image univ a nonempty
  have ub : ‖T‖ ≤ a i := signed_diagonal_bound b b T a z.eval (pos i) fun j =>
    (abs_of_nonneg (pos j)).le.trans (mx j (mem_univ _))
  have lo := T.le_opNorm (b i)
  change ‖(∑ i, A i) (b i)‖ ≤ ‖T‖ * ‖b i‖ at lo
  rw [z.eval,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos i),b.orthonormal.1,
    mul_one,mul_one] at lo
  exact ⟨b i,b.orthonormal.1 i,by rw [z.eval,show a i = ‖∑ i, A i‖ from le_antisymm lo ub]⟩

end Sketch
end BGT.Gap.Power.Rotations
