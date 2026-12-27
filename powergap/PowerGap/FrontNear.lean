/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNarrow

/-! A gap on all words of an approximately realized model. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.shadow (v : Case G W l n b c) (lift : Admits LinearIsometry.id C G m δ)
    (e : 0 ≤ δ) (len : k*m ≤ l) (fit : 2*(k*δ + ((l:ℝ)^100)⁻¹) ≤ η)
    (sm : η ≤ 1/4000) : Narrow C k η := by
  have liftOne : ∀ X ∈ C^k, ∃ M ∈ W, ‖op X-M‖ ≤ k*δ + ((l:ℝ)^100)⁻¹ := by
    intro X x
    have sub : C ⊆ symmetric C := fun _ h => mem_insert_of_mem (mem_union_left _ h)
    obtain ⟨Y,y,g⟩ := lift.word e (pow_subset_pow_left sub x)
    obtain ⟨M,m,h⟩ := v.full.2 Y (pow_subset_pow_right (mem_insert_self _ _) len y)
    have price : ‖op Y-op X‖ ≤ k*δ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) g
    exact ⟨M,m,(norm_sub_le_norm_sub_add_norm_sub _ (op Y) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le price) h)⟩
  intro X x Y y close
  obtain ⟨M,hM,p⟩ := liftOne _ x
  obtain ⟨N,hN,q⟩ := liftOne _ y
  exact (near_centers (v.full.1 M hM N hN) p q
    (by linarith only [close,fit,sm])).trans fit

end Front
end BGT.Gap.Power.Rotations
