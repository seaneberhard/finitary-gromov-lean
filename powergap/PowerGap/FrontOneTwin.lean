/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOneChart

/-! Tracing out all but two slots of a listed tensor gives its four-slot contraction. -/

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


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}


omit [Fintype Ω] [Fintype A₀] in
theorem Listed.coord (h : Listed tag b₀ u L z)
    (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    u ((splitSet {tag} D₀).symm (f,g)) = mat (z (L g)) (b₀ (f (lone tag))) := by
  rw [h _,lone_chart]

theorem Listed.energy (h : Listed tag b₀ u L z) :
    ∑ i, ‖u i‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← (loneChart tag D₀).symm.sum_comp,Fintype.sum_prod_type,sum_comm,← L.sum_comp]
  simp only [h _,Equiv.apply_symm_apply,pair_norm b₀]

abbrev leftSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inl (lone tag))
abbrev rightSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inr (lone tag))
abbrev lastSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inr ()

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_three (tag : Ω) : ThreeIndex (leftSlot tag) (rightSlot tag) (lastSlot tag) := by
  refine ⟨by simp [leftSlot,rightSlot],by simp [leftSlot,lastSlot],
    by simp [rightSlot,lastSlot],?_⟩
  rintro ((i|j)|⟨⟩)
  · rw [lone_eq i];exact Or.inl rfl
  · rw [lone_eq j];exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Listed.twin (h : Listed tag b₀ u L z) (x : Twin ({tag} : Finset Ω) → D₀) :
    twinRows b₀ {tag} u x =
      doubleRow b₀ z (x (leftSlot tag)) (x (rightSlot tag)) (x (lastSlot tag)) := by
  rw [twinRows,mixedRows_basis,doubleRow,← L.sum_comp]
  simp only [h.coord]
  rfl


end Front
end BGT.Gap.Power.Rotations
