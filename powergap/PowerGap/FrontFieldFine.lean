/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHorizon

/-! A fine cover of long products on the scalar block, with no separation assumed after compression. -/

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


variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.fine (u : v₂ ⊆ v₁) (le : (q:ℝ) ≤ tower t 22830000) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^100292480) ∧
      ∀ X ∈ (relatives v₂ D₁)^(q*reach st h), ∃ A ∈ C,
        ‖op X-A‖ ≤ 5*(tower t 22830000)⁻¹ := by
  classical
  obtain ⟨l,b⟩ := cut.long_fit le
  have d := cut.time.1
  have a := projected st.data.full.2 (cut.lifted u) (by positivity) l
  have f : relatives v₂ D₁ ⊆ symmetric (relatives v₂ D₁) :=
    fun _ m => mem_insert_of_mem (mem_union_left _ m)
  refine ⟨W.image (compress (L.comp M)),card_image_le.trans st.data.num,?_⟩
  intro X hx
  obtain ⟨A,m,z⟩ := a X (pow_subset_pow_left f hx)
  rw [Nat.cast_pow,Nat.cast_ofNat] at z
  exact ⟨_,mem_image_of_mem _ m,z.trans b⟩

theorem Chosen.long_cover (u : v₂ ⊆ v₁) (ne : v₂.Nonempty)
    {Z : Finset (Rot E')} (sub : Z ⊆ (relatives v₂ D₁)^(reach st h))
    (le : (q:ℝ) ≤ tower t 22830000) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^100292480) ∧
      LongCover Z C q (5*(tower t 22830000)⁻¹) := by
  have g := sym_sub (W:=relatives v₂ D₁) (D:=Z) (a:=reach st h)
    (by rw [relative_symmetric ne]; exact sub)
  rw [relative_symmetric ne] at g
  obtain ⟨C,a,b⟩ := cut.fine u le
  rw [Nat.mul_comm, pow_mul] at b
  exact ⟨C,a,fun _ hx => b _ (pow_subset_pow_left g hx)⟩


end Front
end BGT.Gap.Power.Rotations
