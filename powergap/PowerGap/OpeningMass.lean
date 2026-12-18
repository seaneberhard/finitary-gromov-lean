/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningMoments
public import PowerGap.BalancedAdjoint

/-! The power average costs an inverse length in the total dimension and a first moment on the prescribed rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E]

theorem OpeningWord.ad_mass (w : OpeningWord t v J W) (big : 600001 ≤ t) :
    realTr (adjoint (adAverage W (balancedLength t v))*adAverage W (balancedLength t v)) ≤
      2*dR E^2 / power t (2*v-5005) := by
  have i := w.lo
  rw [power,Nat.cast_pow]
  exact Spectrum.ad_mass big (by omega) w.squares

theorem OpeningWord.edge_mass (w : OpeningWord t v J W) (big : 600001 ≤ t)
    (P : Submodule ℝ E) :
    realTr (adjoint (edges P*adAverage W (balancedLength t v))*(edges P*adAverage W (balancedLength t v))) ≤
      4*dR P*dR E / power t 22822 := by
  let L := balancedLength t v
  have pl : 0 < (L:ℝ) := Nat.cast_pos.mpr (balancedLength_pos big v)
  have z : 0 ≤ dR E*openingLimit t :=
    mul_nonneg (dR_nonneg E) (invPower_pos big _).le
  have diag (i : ℕ) : edgeWeight W i i = dR E := by
    rw [edgeWeight,mul_inv_cancel,map_one,realTr_one,abs_of_nonneg (dR_nonneg E)]
  have sq := diagonal_sum z diag w.off
  have sc : edges P * adAverage W L = (L:ℝ)⁻¹ • (edges P * adSum W L) := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_smul (edges P) (L:ℝ)⁻¹ (adSum W L y)
  change realTr (adjoint (edges P*adAverage W L)*(edges P*adAverage W L)) ≤ _
  rw [sc,realTr_scale_square]
  have a := (edge_sum P W L).trans
    (mul_le_mul_of_nonneg_left sq (by have := dR_nonneg P; positivity))
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans ?_
  have b : (L:ℝ)⁻¹ ≤ openingLimit t := invPower_mono big (show 22822 ≤ 2*v by have i := w.lo; omega)
  have le := mul_le_mul_of_nonneg_left b (mul_nonneg (dR_nonneg P) (dR_nonneg E))
  change ((L:ℝ)⁻¹)^2*(2*dR P*(L*(dR E+L*(dR E*openingLimit t)))) ≤ _
  rw [div_eq_mul_inv]
  change _ ≤ 4*dR P*dR E*openingLimit t
  field_simp at le ⊢
  linarith only [le]

end Sketch
end BGT.Gap.Power.Rotations
