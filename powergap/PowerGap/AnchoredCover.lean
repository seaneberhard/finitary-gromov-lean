/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SquareRecord

/-! Use one anchor for the whole probe cell so that the remaining record has square size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem compressed_recovery {A : Rot E} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (rec : ‖compression P (A⁻¹*V)-compression P (A⁻¹*W)‖ ≤ ((2:ℝ)^18)⁻¹)
    (v : ‖(op V-op A)*mat Y‖ ≤ (tower t 4)⁻¹)
    (w : ‖(op W-op A)*mat Y‖ ≤ (tower t 4)⁻¹)
    (ne : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  have g := anchored_motion (seen_complement big dim cut v)
  have h := anchored_motion (seen_complement big dim cut w)
  have z : ‖Pᗮ.starProjection*(op (A⁻¹*V)-op (A⁻¹*W))‖ ≤ 6/100000 := by
    rw [← sub_sub_sub_cancel_right (op (A⁻¹*V)) (op (A⁻¹*W)) 1,mul_sub Pᗮ.starProjection]
    exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (by norm_num))
  have r : ‖(op (A⁻¹*V)-op (A⁻¹*W))*Pᗮ.starProjection‖ ≤ 3/100000 := by
    rw [map_mul,map_mul,← mul_sub,mul_assoc,op_left]
    exact seen_complement big dim cut ne
  have u := compression_triangle rec (z.trans (by norm_num)) (r.trans (by norm_num))
  rw [map_mul,map_mul,← mul_sub,op_left] at u
  exact u.trans_eq (by change (3:ℝ)/10000 = widthAt (t^300000) 3 0; norm_num [widthAt])

theorem small_anchored_square {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*mat Y‖ ≤ (tower t 4)⁻¹) :
    price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ P)) := by
  obtain ⟨a,ha⟩ := ne
  let F := fun x => (U a)⁻¹*U x
  obtain ⟨f,b,c⟩ := realization r (fun x => compression P (F x)) ((2:ℝ)^18)⁻¹
  refine cells.bound ⟨f,b.trans (compression_cost P r F 18),fun x hx y hy h eq => ?_⟩
  exact compressed_recovery (A := U a) big dim cut (c _ hx _ hy h eq)
    (near _ hx _ ha) (near _ hy _ ha) (near _ hx _ hy)

end Sketch
end BGT.Gap.Power.Rotations
