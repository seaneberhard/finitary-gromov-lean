/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThreeCut

/-! All six proper cuts of the four-slot tensor, in the slot order used by the sign test. -/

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


omit [Fintype D₀] in
theorem ThreeIndex.index (w : ThreeIndex i₀ j₀ k₀) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    ∃ i : Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ := by
  rcases h with h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact ⟨i,.inl hi⟩
  have e : (univ : Finset Ω) = {i₀,j₀,k₀} := by
    ext l
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using w.all l
  have a : Fintype.card Ω = 3 := by
    rw [← card_univ,e]
    simp [w.ab,w.ac,w.bc]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show oᶜ.card = 1 by rw [card_compl,a,h])
  exact ⟨i,.inr (by rw [← hi,compl_compl])⟩

theorem TripleFlat.cuts (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    purity (splitSet o D₀) u ≤ a^2 * ∑ x, ‖u x‖^2 := by
  obtain ⟨i,m⟩ := w.index o h
  rcases w.all i with rfl|rfl|rfl
  · exact w.bounds (sq_nonneg _) (doubleRow b₀ z) eq
      (t.direct b₀) (t.first_vector b₀) o m
  · exact w.swap.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j i k) eq
      (t.middle b₀) (t.middle_vector b₀) o m
  exact w.last.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j k i) eq
    (t.last b₀) (t.last_vector b₀) o m

end Front
end BGT.Gap.Power.Rotations
