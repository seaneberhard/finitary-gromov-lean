/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableSum
public import PowerGap.ProjectionCapture
public import PowerGap.ScalarBasis

/-! A spectral cut of the scalar average preserves capture and commutes with the scalar field. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

theorem Captures.pull (a : Captures s F r ε δ Q) (p : 0 ≤ δ)
    (low : Below (enlarge J (enlarge K Q.starProjection)) P θ) (fit : θ ≤ δ^2) :
    Captures s F r ε (δ+δ) P := by
  intro R rank fix x hx u
  have e := (enlarge_pos J K Q x).trans (low x hx)
  rw [u,one_pow,mul_one] at e
  have l := le_of_sq_le_sq (e.trans fit) p
  have m := a.unit rank fix (show Qᗮ.starProjection x ∈ Qᗮ from
    (Qᗮ.orthogonalProjectionOnto x).prop)
  have n := mul_le_of_le_one_right p ((Qᗮ.norm_starProjection_apply_le x).trans_eq u)
  rw [← starProjection_add_starProjection_orthogonal (K := Q) x,map_add]
  exact (norm_add_le _ _).trans (add_le_add ((R.norm_starProjection_apply_le _).trans l) (m.trans n))

theorem StableRefine (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r τ) (rank : 5*r ≤ finrank ℝ E)
    (small : finrank ℝ Q ≤ r) (fixed : Fixed D id Q.starProjection η)
    (gp : 0 < g) (fee : (finrank ℝ E:ℝ)^2*(g⁻¹*(4*η)) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧ forbidden J K P = P ∧
      Fixed D id P.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(4*η))) ∧
      Below (enlarge J (enlarge K Q.starProjection)) P (0+(finrank ℝ E:ℝ)*g) := by
  let S := enlarge J (enlarge K Q.starProjection)
  have a : (J = 0 ∨ Imaginary J) ∧ (K = 0 ∨ Imaginary K) := by
    rcases jk with ⟨j,k⟩|⟨j,k⟩|⟨j,k,_⟩ <;> tauto
  have b : Fixed D id S (4*η) := by
    intro U hu
    refine (enlarge_move a.1 (cj U hu) (enlarge_move a.2 (ck U hu) (fixed U hu))).trans_eq ?_
    ring
  obtain ⟨P,rk,low,comm⟩ := (enlarge_below J K Q).precise
    (by have := forbidden_rank J K Q;omega) hard
    (enlarge_symm J (enlarge_symm K Q.starProjection_isSymmetric)) b gp fee
  have c (X : E →L[ℝ] E) (u : X*S=S*X) : P.starProjection*X=X*P.starProjection := by
    have v := comm X
    change ‖_‖ ≤ _*(g⁻¹*‖S*X-X*S‖) at v
    rw [u,sub_self,norm_zero,mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_le_zero_iff.mp v)
  obtain ⟨j,k⟩ := enlarge_both jk Q.starProjection
  exact ⟨P,rk,forbidden_eq (c J j) (c K k),fun U hu =>
    (comm _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (b U hu) (inv_pos.mpr gp).le) (by positivity)),low⟩

end Sketch
end BGT.Gap.Power.Rotations
