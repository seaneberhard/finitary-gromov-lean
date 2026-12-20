/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnCover
public import PowerGap.ProjectionProduct
public import PowerGap.RotatedCell
public import PowerGap.FineMovement
public import PowerGap.TurnCut
public import PowerGap.RetentionBudget

/-! Rotate the same probe list fifty times and record a single final compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem turned_price [Nonempty D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^1164730)
    {samples : ℕ} (ys : samples ≤ 3000001) (fee : Fintype.card I*t^samples ≤ t^1899939)
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 1164960))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^samples)))
    (small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      price s U ((weak big).ρ 0) ≤ 2^((turns t (finrank ℝ E))*(finrank ℝ E*t^1899968)+(18+3)*(k*k)) := by
  have tp : 0 < t := by omega
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3799994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨P,rank,cut⟩ := small
  have one : 1 ∈ relatives s U := by
    obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel (U x)⟩
  obtain ⟨q,bd,drop⟩ := auxiliary_drops a one rank
  have bd' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 1164960 ≤ 1164975)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bd
  have record : ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
      ∃ z ⊆ r, z.Nonempty ∧
        price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^1899968)*price z U ((weak big).ρ 0) ∧
          ∀ x ∈ z, ∀ y ∈ z, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P W‖ ≤
            3/100000000 := by
    intro W hw r inc n
    obtain ⟨z,sub,nz,keep,m⟩ := rotated_cell a b ord ys fee test u energy bd' W hw r inc n
    exact ⟨z,sub,nz,keep,fun x hx y hy => cell_difference big a.dim cut (m x hx y hy)⟩
  obtain ⟨r,_,nr,keep,X,xp,xm,cells⟩ := repeat_cells ne drop record le_rfl
  obtain ⟨k,rk,card⟩ := turn_cover r nr U big xp xm cells
  exact ⟨k,rk,keep.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ card)⟩

end Sketch
end BGT.Gap.Power.Rotations
