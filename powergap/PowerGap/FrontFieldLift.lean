/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSimFamily

/-! The two fixed isometries compose, so every relative field letter lifts with linear error. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut


theorem Chosen.track_all (u : v₂ ⊆ v₁) :
    Tracks v₂ (fun i => (i:Rot F)) D₁ (L.comp M) (R.comp N) (2*st.frames.track h) := by
  intro i hi v
  have a := st.link i (cut.sub (u hi)) (M v)
  rw [M.norm_map] at a
  have b : ‖R (B₀ i (M v))-R (N (D₁ i v))‖ ≤ st.frames.track h*‖v‖ := by
    rw [← map_sub,R.norm_map]
    exact cut.track _ (u hi) v
  exact (norm_sub_le_norm_sub_add_norm_sub _ (R (B₀ i (M v))) _).trans
    ((add_le_add a b).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [cut.time.2.1]) (norm_nonneg _)))

variable [DecidableEq (Rot E')]

theorem Chosen.lifted (u : v₂ ⊆ v₁) :
    Admits (L.comp M) (relatives v₂ D₁) G 2 (4*st.frames.track h) := by
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  have base (x : ↥G) : (x:Rot F) ∈ (symmetric G)^1 := by
    rw [pow_one]
    exact mem_insert_of_mem (mem_union_left _ x.2)
  refine ⟨(i:Rot F)⁻¹ * j,?_,?_⟩
  · rw [show (2:ℕ) = 1+1 by decide,pow_add]
    exact mul_mem_mul (shadow_inv (base i)) (base j)
  rw [show 4*st.frames.track h = 2*(2*st.frames.track h) by ring]
  exact track_pair (cut.track_all u) hi hj


end Front
end BGT.Gap.Power.Rotations
