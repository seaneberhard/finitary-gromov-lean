/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualRoom

/-! A rank improvement on the large complement for every almost scalar operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


theorem Selected.rank_error (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (m : Scaled M) (field : ∀ X ∈ relatives v B, M*op X = op X*M)
    (a : RankError (W-M) (8*t^53935000) (4*(tower t 22830000)⁻¹)) :
    RankError (Pᗮ.starProjection*(W-M)) (t^31500000) ((testScale t)^3)⁻¹ := by
  obtain ⟨big,dim,step,small,room⟩ := z.test_room
  have p := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have pos := tower_pos t 22830000
  obtain ⟨root,gap,fee⟩ := residual_scale big (Nat.cast_nonneg _) dim
    (by positivity) small p
  have fp : Fixed (relatives v B) id P.starProjection (testScale t * rankTime t k η i) :=
    fun _ h => (d.fixed _ (rel_sub sub.1 h)).trans (le_mul_of_one_le_left p (by linarith))
  obtain ⟨Q,h,r,f,w⟩ := residual_cut a m room n root field move fp
    (by positivity) (by positivity) gap
  have e := fee.trans (mul_le_mul_of_nonneg_right step p)
  exact rankError_proj (d.small z cap stop sub h (by omega) (fun _ x => (f _ x).trans e)) w


end Front
end BGT.Gap.Power.Rotations
