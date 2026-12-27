/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietScale

/-! Both the tracked space and its complement are approximately preserved after taking relatives. -/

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
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

theorem preserve_range (a : Tracks s A B L R δ) (hb : b ∈ s) :
    Preserves s A (A b) L.toLinearMap.range (2*δ) := by
  intro i hi v
  obtain ⟨w,h⟩ := v.prop
  change L w = (v:F) at h
  let x := ((A b)⁻¹*A i) (L w)
  let z := (B b)⁻¹ * B i
  have near : ‖x-L (z w)‖ ≤ 2*δ*‖w‖ := track_pair a hb hi w
  have e := (L.toLinearMap.rangeᗮ.norm_starProjection_apply_le _).trans near
  have zero : L.toLinearMap.rangeᗮ.starProjection (L (z w)) = 0 := by
    rw [starProjection_orthogonal_val,starProjection_eq_self_iff.mpr
      (show L (z w) ∈ L.toLinearMap.range from ⟨_,rfl⟩),sub_self]
  rw [map_sub,zero,sub_zero,starProjection_orthogonal_val] at e
  rw [← norm_coe,← h,L.norm_map]
  exact e

variable [Finite I] [DecidableEq (Rot F)]

theorem Force.tracked (h : Force s A q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r ≤ finrank ℝ F) (small : finrank ℝ F ≤ finrank ℝ E + q)
    (a : Tracks t A B L R δ) (d : 0 ≤ δ) (fit : 8*δ ≤ ρ) :
    ∃ V ⊆ (relatives t A)^(p^4), UDSeparated V (1/10000) ∧
      2^(finrank ℝ F*y) < V.card ∧
      ∀ X ∈ V, Quiet L.toLinearMap.range X (((p:ℝ)^7)⁻¹) := by
  obtain ⟨i,hi⟩ := sub.2.1
  have sm : finrank ℝ L.toLinearMap.rangeᗮ ≤ q := by
    have rank := LinearMap.finrank_range_of_inj (f:=L.toLinearMap) L.injective
    have := L.toLinearMap.range.finrank_add_finrank_orthogonal
    omega
  exact h.near_corner sub big tiny cost sm (preserve_range a hi)
    (preserve_complement a d hi) (by positivity) (by linarith only [fit])


end Front
end BGT.Gap.Power.Rotations
