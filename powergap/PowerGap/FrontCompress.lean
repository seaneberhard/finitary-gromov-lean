/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLift

/-! An arbitrary long cover transfers to the small space through the common isometry. -/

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def compress (L : E →ₗᵢ[ℝ] F) (M : F →L[ℝ] F) : E →L[ℝ] E :=
  (down L).comp (M.comp (inc L))

theorem compress_near {M : F →L[ℝ] F} (d : 0 ≤ δ) (a : Shadows L U X δ)
    (near : ‖op U-M‖ ≤ η) :
    ‖op X-compress L M‖ ≤ δ+η := by
  have ep := (norm_nonneg _).trans near
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg d ep)
  intro v
  change ‖X v-down L (M (L v))‖ ≤ _
  have z := down_le L (L (X v)-M (L v))
  rw [map_sub,down_on] at z
  refine z.trans ((norm_sub_le_norm_sub_add_norm_sub _ (U (L v)) _).trans ?_)
  have e := ((op U-M).le_opNorm (L v)).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  rw [L.norm_map] at e
  rw [norm_sub_rev,add_mul]
  exact add_le_add (a v) e

variable [DecidableEq (Rot E)] [DecidableEq (Rot F)]
  {W : Finset (Rot E)} {G : Finset (Rot F)} {C : Finset (F →L[ℝ] F)}

def LongCover (G : Finset (Rot F)) (C : Finset (F →L[ℝ] F)) (l : ℕ) (η : ℝ) :=
  ∀ U ∈ (symmetric G)^l, ∃ M ∈ C, ‖op U-M‖ ≤ η

theorem projected (cover : LongCover G C l η)
    (a : Admits L W G k δ) (d : 0 ≤ δ) (len : j*k ≤ l) :
    ∀ X ∈ (symmetric W)^j, ∃ M ∈ C, ‖op X-compress L M‖ ≤ j*δ+η := by
  intro X mem
  obtain ⟨U,u,z⟩ := a.word d mem
  obtain ⟨M,m,h⟩ := cover _ (pow_subset_pow_right (mem_insert_self _ _) len u)
  exact ⟨M,m,compress_near (by positivity) z h⟩

end Front
end BGT.Gap.Power.Rotations
