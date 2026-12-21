/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnSpectrum
public import PowerGap.AnchoredCover

/-! Only the final high singular directions of the product have to be recorded. -/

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

theorem turned_recovery {A : Rot E} (big : 6000001 ≤ t)
    (rec : ‖compression P (A⁻¹*V)-compression P (A⁻¹*W)‖ ≤ ((2:ℝ)^18)⁻¹)
    (v : ‖(op V-op A)*Pᗮ.starProjection‖ ≤ 6/100000)
    (w : ‖(op W-op A)*Pᗮ.starProjection‖ ≤ 6/100000)
    (ne : ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 6/100000) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  have g := anchored_motion v
  have h := anchored_motion w
  have z : ‖Pᗮ.starProjection*(op (A⁻¹*V)-op (A⁻¹*W))‖ ≤ 12/100000 := by
    rw [← sub_sub_sub_cancel_right (op (A⁻¹*V)) (op (A⁻¹*W)) 1,mul_sub Pᗮ.starProjection]
    exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (by norm_num))
  have r : ‖(op (A⁻¹*V)-op (A⁻¹*W))*Pᗮ.starProjection‖ ≤ 6/100000 := by
    rw [map_mul,map_mul,← mul_sub,mul_assoc,op_left]
    exact ne
  have u := compression_triangle rec z r
  rw [map_mul,map_mul,← mul_sub,op_left] at u
  exact u.trans_eq (by change (3:ℝ)/10000 = widthAt (t^300000) 3 0; norm_num [widthAt])

theorem turned_square {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*Pᗮ.starProjection‖ ≤ 6/100000) :
    price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ P)) := by
  obtain ⟨a,ha⟩ := ne
  let F := fun x => (U a)⁻¹*U x
  obtain ⟨f,b,c⟩ := realization r (fun x => compression P (F x)) ((2:ℝ)^18)⁻¹
  refine cells.bound ⟨f,b.trans (compression_cost P r F 18),fun x hx y hy h eq => ?_⟩
  exact turned_recovery (A := U a) big (c _ hx _ hy h eq)
    (near _ hx _ ha) (near _ hy _ ha) (near _ hx _ hy)

theorem turn_cover {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t) (h : ‖D‖ ≤ 1)
    (size : ‖vec D‖^2*(power t 507)^(turns t (finrank ℝ E)) ≤ finrank ℝ E)
    (test : ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*D‖ ≤
      (↑((turns t (finrank ℝ E)):ℕ):ℝ)*(3/100000000)) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧ price r U ((weak big).ρ 0) ≤ 2^((18+3)*(k*k)) := by
  obtain ⟨Q,qk,cut⟩ := turn_spectrum big h size
  refine ⟨_,qk,turned_square r ne U big ?_⟩
  intro x hx y hy
  let B := op (U x)-op (U y)
  have g : ‖B‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have e : B*Qᗮ.starProjection = (B-B*D)*Qᗮ.starProjection + B*(D*Qᗮ.starProjection) := by
    rw [sub_mul B (B*D),mul_assoc B D,sub_add_cancel]
  change ‖B*Qᗮ.starProjection‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Qᗮ.starProjection_norm_le).trans (test x hx y hy)))
    ((norm_mul_le _ _).trans (mul_le_mul g cut (norm_nonneg _) (by norm_num)))).trans ?_)
  have f : ((turns t (finrank ℝ E):ℕ):ℝ) ≤ 1600 := by exact_mod_cast (turns_bound t (finrank ℝ E)).2
  linarith only [f]

end Sketch
end BGT.Gap.Power.Rotations
