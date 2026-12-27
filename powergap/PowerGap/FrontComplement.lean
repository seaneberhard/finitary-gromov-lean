/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCheap

/-! A two-sided track supplies near preservation of its entire complementary space after one rebase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ F] {b : I}

theorem preserve_complement (a : Tracks s A B L R δ) (d : 0 ≤ δ) (hb : b ∈ s) :
    Preserves s A (A b) (L.toLinearMap.range)ᗮ (2*δ) := by
  have w : Tracks s (fun i => (A b)⁻¹*A i) (fun i => (B b)⁻¹*B i) L L (2*δ) :=
    fun _ hi => track_pair a hb hi
  intro i hi v
  have e := w.off_diagonal hi (by positivity) v
  let x := (A b).symm (A i v)
  have h : x-L.toLinearMap.rangeᗮ.starProjection x = L.toLinearMap.range.starProjection x :=
    sub_eq_iff_eq_add.mpr (starProjection_add_starProjection_orthogonal
      (K:=L.toLinearMap.range) x).symm
  rw [h]
  exact e

theorem complement (a : Tracks s A B L R δ) (d : 0 ≤ δ) (tiny : 2*δ < 1) (hb : b ∈ s) :
    ∃ T : I → Rot ↥(L.toLinearMap.rangeᗮ),
      Follows s A (A b) (L.toLinearMap.range)ᗮ T (4*δ) := by
  rw [show 4*δ=2*(2*δ) by ring]
  exact (preserve_complement a d hb).letters (by positivity) tiny

variable {P : Submodule ℝ F} {T : I → Rot P}

omit [FiniteDimensional ℝ F] in
theorem follow_columns (w : Follows s A U P T η) (ep : 0 ≤ η)
    {i j : I} (x : i ∈ s) (y : j ∈ s) (d : 0 ≤ ρ) (close : ‖op (T i)-op (T j)‖ ≤ ρ) :
    ‖columns P (A i)-columns P (A j)‖ ≤ ρ+2*η := by
  have e : Tracks s A T P.subtypeₗᵢ (U.toLinearIsometry.comp P.subtypeₗᵢ) η := w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← P.subtypeₗᵢ.norm_map v]
  exact e.near x y close v

end Front
end BGT.Gap.Power.Rotations
