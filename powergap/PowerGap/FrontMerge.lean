/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLeaves

/-! Recombination of the two terminal models on a common subset of labels. -/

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
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {M : Rot E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r : ℕ}

theorem Leaves.merge (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : Leaves s D q r η) (y : Leaves s T q r η) (fit : 2*δ + η ≤ ρ) :
    Leaves s B q r ρ := by
  obtain ⟨u,G,f,c₁,w₁,k₁⟩ := x
  obtain ⟨v,H,g,c₂,w₂,k₂⟩ := y
  refine ⟨u.combine v,M * pair P G H,fun i => u.union v (f i) (g i),?_,?_,?_⟩
  · change Fintype.card (u.idx ⊕ v.idx) * r ≤ _
    rw [Fintype.card_sum,add_mul]
    exact (Nat.add_le_add c₁ c₂).trans_eq P.finrank_add_finrank_orthogonal
  · intro i hi
    rw [Model.act_union]
    exact (join_price a b pos hi (w₁ _ hi) (w₂ _ hi)).trans fit
  rintro (j|j)
  · exact k₁ j
  exact k₂ j

end Front
end BGT.Gap.Power.Rotations
