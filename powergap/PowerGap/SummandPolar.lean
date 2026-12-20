/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CentralPolar

/-! The polar factor preserves each self-adjoint symmetry commuting with the contraction. This is the symmetric version of the central polar estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem self_gram_commutes (j : adjoint J = J) (comm : A*J = J*A) :
    adjoint A*A*J = J*(adjoint A*A) := by
  have e := congrArg adjoint comm
  rw [transpose_mul,transpose_mul,j] at e
  rw [mul_assoc,comm,← mul_assoc,← e,mul_assoc]

theorem symmetric_polar (T : E →L[ℝ] E) (pos : 0 ≤ ε) (small : ε ≤ 1/2)
    (upper : ‖T‖ ≤ 1) (lower : ∀ v : E, (1-ε)*‖v‖ ≤ ‖T v‖) :
    ∃ U : Rot E, ‖op U - T‖ ≤ ε ∧
      ∀ J : E →L[ℝ] E, adjoint J = J → T*J = J*T → op U*J = J*op U := by
  obtain ⟨b,a,d,_⟩ := gram_diagonal (Y := T)
  let w := fun i => ‖T (b i)‖
  have bounds (i) : 1-ε ≤ w i ∧ w i ≤ 1 := by
    have lo := lower (b i)
    have hi := T.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one,mul_one] at lo hi
    exact ⟨lo, hi.trans upper⟩
  have wp (i) : 0 < w i := lt_of_lt_of_le (by linarith) (bounds i).1
  have eig (i) : w i^2 = a i := gram_length d i
  have lo (i) : 1/4 ≤ a i := by nlinarith [(bounds i).1,eig i]
  let u := fun i => (w i)⁻¹ • T (b i)
  have orth : Orthonormal ℝ u := by
    constructor
    · intro i
      dsimp only [u]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (wp i).le)]
      exact inv_mul_cancel₀ (wp i).ne'
    · intro i j ne
      dsimp only [u]
      rw [inner_smul_left,inner_smul_right,← T.adjoint_inner_right]
      have h : adjoint T (T (b j)) = a j • b j := d.eval j
      rw [h,inner_smul_right,b.orthonormal.inner_eq_zero ne]
      simp
  have span := orth.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  let c := OrthonormalBasis.mk orth span.ge
  have scaled (i) : T (b i) = w i • c i := by
    dsimp only [c]
    rw [OrthonormalBasis.coe_mk]
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ (wp i).ne',one_smul]
  let U := b.equiv c (Equiv.refl _)
  have ub (i) : op U (b i) = c i := b.equiv_apply_basis c (Equiv.refl _) i
  refine ⟨U,diagonal_bound b c _ (fun i => 1 - w i) ?_ pos ?_,?_⟩
  · intro i
    rw [sub_apply,ub,scaled,sub_smul,one_smul]
  · intro i
    exact ⟨sub_nonneg.mpr (bounds i).2,sub_le_comm.mp (bounds i).1⟩
  intro J j comm
  let F := basisOp b (fun i => (w i)⁻¹)
  have eq : op U = T*F := by
    refine basis_ext b fun i => ?_
    rw [ub]
    change _ = T (basisOp b _ (b i))
    rw [basisOp_apply,map_smul,scaled,smul_smul,inv_mul_cancel₀ (wp i).ne',one_smul]
  have lip (i j) : |(w i)⁻¹-(w j)⁻¹| ≤ ((1/4:ℝ)^3)⁻¹*|a i-a j| := by
    have f (x) : √(a x) = w x := by rw [← eig,Real.sqrt_sq (wp _).le]
    simpa only [f] using inv_root_lip (by norm_num) (by norm_num) (lo i) (lo j)
  have e : F*J = J*F := d.commutes (basis_diagonal _ _) (by positivity) lip
    (self_gram_commutes j comm)
  rw [eq,mul_assoc,e,← mul_assoc,comm,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
