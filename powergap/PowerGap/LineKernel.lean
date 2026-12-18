/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ColumnControl
public import PowerGap.CornerProjection

/-! Project only the diagonal field lines in the complementary corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

def freeBasis (P : Submodule ℝ E) (i : Fin (finrank ℝ Pᗮ)) : E :=
  (stdOrthonormalBasis ℝ Pᗮ) i

abbrev LineData (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (i : Fin (finrank ℝ Pᗮ)) → fieldLine J K (freeBasis P i)

def lineData (J K : E →L[ℝ] E) (P : Submodule ℝ E) : (E ⊗[ℝ] E) →ₗ[ℝ] LineData J K P where
  toFun Z i := (fieldLine J K (freeBasis P i)).orthogonalProjectionOnto
    (Pᗮ.starProjection (mat Z (freeBasis P i)))
  map_add' Z Y := by
    funext i
    simp only [map_add,add_apply,Pi.add_apply]
  map_smul' a Z := by
    funext i
    simp only [map_smul,smul_apply,Pi.smul_apply,RingHom.id_apply]

def lineTest (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (LinearMap.ker (lineData J K P))ᗮ

theorem lineTest_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (lineTest J K P) ≤ 4*finrank ℝ E := by
  let f := lineData J K P
  have u := LinearMap.finrank_range_add_finrank_ker f
  have y := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker f)
  have p : finrank ℝ (LineData J K P) ≤ 4*finrank ℝ E := by
    unfold LineData
    rw [finrank_pi_fintype]
    refine (sum_le_sum (g := fun _ => 4) (fun i _ => line_rank_le _ _ _)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ Pᗮ.finrank_le
  have z := (LinearMap.range f).finrank_le.trans p
  change finrank ℝ (LinearMap.ker f)ᗮ ≤ _
  omega

theorem lineTest_perp (h : X ∈ (lineTest J K P)ᗮ) (i : Fin (finrank ℝ Pᗮ)) :
    Pᗮ.starProjection (mat X (freeBasis P i)) ∈ (fieldLine J K (freeBasis P i))ᗮ := by
  rw [lineTest,orthogonal_orthogonal] at h
  have a := congrFun (LinearMap.mem_ker.mp h) i
  rw [← starProjection_apply_eq_zero_iff]
  exact congrArg (fun x : fieldLine J K (freeBasis P i) => (x:E)) a

end Sketch
end BGT.Gap.Power.Rotations
