/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatHarmonic

/-! A variational bound for adjoining a projection that moves a fresh direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

def energy (S A : E →L[ℝ] E) :=
  ‖vec (1-A)‖^2 + ⟪vec (S*A),vec A⟫

theorem energy_sum {D : Type} [Fintype D] (b : OrthonormalBasis D ℝ E) (S A : E →L[ℝ] E) :
    energy S A = ∑ i, (‖b i - A (b i)‖^2 + ⟪S (A (b i)),A (b i)⟫) := by
  rw [energy,vec_norm b,pair_inner b,mat_vec,mat_vec,sum_add_distrib]
  rfl

theorem energy_zero (S : E →L[ℝ] E) : energy S 0 = finrank ℝ E := by
  rw [energy_sum (stdOrthonormalBasis ℝ E)]
  simp [Orthonormal.norm_eq_one (stdOrthonormalBasis ℝ E).orthonormal]

theorem unit_basis (p : ‖x‖ = 1) :
    ∃ (u : Finset E) (b : OrthonormalBasis u ℝ E) (j : u), b j = x := by
  have ortho : Orthonormal ℝ ((↑) : ({x} : Set E) → E) := by
    refine ⟨fun y => ?_,fun y z n => False.elim (n (Subtype.ext ?_))⟩
    · rw [show y.val = x from y.prop,p]
    · exact (show y.val = x from y.prop).trans (show z.val = x from z.prop).symm
  obtain ⟨u,b,h,hb⟩ := ortho.exists_orthonormalBasis_extension
  exact ⟨u,b,⟨x,h (Set.mem_singleton x)⟩,by rw [hb]⟩

theorem proj_inner (P : Submodule ℝ E) (x : E) :
    ⟪P.starProjection x,x⟫ = ‖P.starProjection x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  have p : P.starProjection (P.starProjection x) = P.starProjection x :=
    starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop
  exact (inner_starProjection_left_eq_right P (P.starProjection x) x).symm.trans
    (by rw [p]) |>.symm

theorem energy_one (p : 0 ≤ δ) (q : δ ≤ ‖P.starProjection x‖)
    (s : ⟪S x,x⟫ ≤ δ^2/4) (A : E →L[ℝ] E) :
    δ^2/4 + ⟪S x,x⟫ ≤ ‖x - A x‖^2 + ⟪P.starProjection (A x),A x⟫ := by
  rw [proj_inner]
  have w : δ ≤ ‖x - A x‖ + ‖P.starProjection (A x)‖ := by
    apply q.trans
    exact (norm_le_norm_sub_add _ (P.starProjection (A x))).trans (by
      rw [← map_sub]
      exact add_le_add_left (norm_starProjection_apply_le _ _) _)
  nlinarith [sq_le_sq' (by linarith : -(‖x - A x‖ + ‖P.starProjection (A x)‖) ≤ δ) w,
    sq_nonneg (‖x - A x‖ - ‖P.starProjection (A x)‖)]

theorem energy_gain (psd : ∀ y, 0 ≤ ⟪S y,y⟫) (u : ‖x‖ = 1) (p : 0 ≤ δ) (q : δ ≤ ‖P.starProjection x‖)
    (s : ⟪S x,x⟫ ≤ δ^2/4) (A : E →L[ℝ] E) :
    ∃ B : E →L[ℝ] E, δ^2/4 + energy S B ≤ energy (S+P.starProjection) A := by
  classical
  obtain ⟨v,b,j,bj⟩ := unit_basis u
  let B := A + rankOne ℝ (x-A x) x
  have same (i) (h : i ≠ j) : B (b i) = A (b i) := by
    simp [B,rankOne_apply,← bj,b.orthonormal.inner_eq_zero (Ne.symm h)]
  have diff : B x = x := by
    simp [B,rankOne_apply,u]
  refine ⟨B,?_⟩
  rw [energy_sum b,energy_sum b,← sum_ite_eq' univ j (fun _ => δ^2/4) |>.trans
    (ite_eq_left (mem_univ j)),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [add_apply,inner_add_left]
  split
  next h =>
    subst i
    rw [bj,diff,sub_self,norm_zero,zero_pow (by decide),zero_add]
    linarith [energy_one p q s A,psd (A x)]
  next h =>
    rw [zero_add,same i h,proj_inner]
    linarith [sq_nonneg ‖P.starProjection (A (b i))‖]

end Sketch
end BGT.Gap.Power.Rotations
