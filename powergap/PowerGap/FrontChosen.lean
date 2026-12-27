/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScalar

/-! The selected scalar block survives every subsequent restriction within a stated cardinal budget. -/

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

abbrev Chosen (st : Stage t w G W s₀ B₀ L R δ ρ) (h : ℕ)
    (v₁ : Finset ↥G) (D₁ : ↥G → Rot E') (M N : E' →ₗᵢ[ℝ] E) (J₁ K₁ : E' →L[ℝ] E') :=
  ScalarBlock s₀ B₀ (t^81122800) (-1) st.frames h v₁ D₁ M N J₁ K₁

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.remain : Shrink s₀ v₁ (2^(h*t^81122800)) :=
  labels_keep st.labels cut.sub cut.price_ok

theorem Chosen.cost (u : Shrink v₁ v₂ (2^(t^81122800))) :
    Shrink s₀ v₂ (2^(t^53935000*t^27187900)) := by
  apply raise_cost (add_cost cut.remain u)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ cut.stage)).trans st.money.2.1

theorem Chosen.size :
    t^53999000 < finrank ℝ E' ∧ finrank ℝ E' ≤ finrank ℝ E ∧
      finrank ℝ E ≤ finrank ℝ E' + 2*t^53935000 := by
  have part := cut.rank
  have l := st.large
  have m := st.money.2.2
  have k := Nat.mul_le_mul_right (t^53935000) cut.stage
  exact ⟨by omega,LinearMap.finrank_le_finrank_of_injective (f:=M.toLinearMap)
    M.injective,by omega⟩

theorem Chosen.cells_all (u : Shrink v₁ v₂ (2^(t^81122800))) (b : ↥G) (hb : b ∈ v₂) :
    Rigid v₂ (fun i => op ((D₁ b)⁻¹*D₁ i)) (t^53935000) (ρ-4*st.frames.track h) ∧
    ∀ Y, Rotations.Controlled v₂ (fun i => (D₁ b)⁻¹*D₁ i) Y (st.frames.test h) →
      Fits Y J₁ K₁ (t^53935000) st.frames.error := by
  have keep : price v₁ B₀ (-1) ≤ 2^(t^81122800)*price v₂ B₀ (-1) := by
    rw [price_labels,price_labels]
    exact u.2.2
  exact ⟨(cut.toRetained.test st.stable st.money.1 u.1 keep hb).hard,
    cut.scalar _ u.1 keep _ hb⟩

theorem Chosen.cells :
    ScalarCells v₁ D₁ J₁ K₁ (t^53935000) (t^81122800) (ρ-4*st.frames.track h)
      (st.frames.test h) st.frames.error :=
  ScalarBlock.cells cut st.stable st.money.1 cut.remain.2.1


end Front
end BGT.Gap.Power.Rotations
