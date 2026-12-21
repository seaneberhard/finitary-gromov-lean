/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConvexAllowance

/-! Extracting a child with an affordable split at the current dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open Submodule

variable {n h r w l i u j : ℕ} {g : ℕ → ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

def ConvexSplit (_l u : ℕ) (g : ℕ → ℕ) (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∃ t ⊆ s, price s U (a.ρ i) ≤ 2^variablePrice n h w (finrank ℝ E) (u^(g (Nat.log u (finrank ℝ E)))) * price t U (a.ρ i) ∧
    ∃ b ∈ t, ∃ P : Submodule ℝ E, u^(g (Nat.log u (finrank ℝ E))) ≤ finrank ℝ P ∧
      u^(g (Nat.log u (finrank ℝ E))) ≤ finrank ℝ Pᗮ ∧
      Preserves t U (U b) P (a.τ i) ∧ Preserves t U (U b) Pᗮ (a.τ i)

/-- Keep all labels in the original domain, and update the two
isometric embeddings when choosing a summand. -/
def ConvexReached (l u j : ℕ) (g : ℕ → ℕ) (W : I → (F ≃ₗᵢ[ℝ] F)) (s₀ : Finset I) (i : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E ≤ n ∧
      i + blockDepth u g (finrank ℝ E) ≤ j ∧
      Tracks s W U L R (a.δ i) ∧ ConvexDense n h l (finrank ℝ E) (price s U (a.ρ i))

theorem convex_next {L R : E →ₗᵢ[ℝ] F}
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 4*n*w ≤ l*h)
    (slots : j*r ≤ n) (sub : s ⊆ s₀) (dim : finrank ℝ E ≤ n)
    (space : i + blockDepth u g (finrank ℝ E) ≤ j)
    (tracks : Tracks s W U L R (a.δ i))
    (high : ConvexDense n h l (finrank ℝ E) (price s U (a.ρ i)))
    (step : ConvexSplit a l u g i s U) :
    ConvexReached a l u j g W s₀ (i+1) := by
  obtain ⟨t,ts,cheap,b,_,P,h₁,h₂,p,q⟩ := step
  have ranks := P.finrank_add_finrank_orthogonal
  have pos := a.rp
  have child₁ := (pow_pos (by omega : 0 < u) _).trans_le h₁
  have child₂ := (pow_pos (by omega : 0 < u) _).trans_le h₂
  have big := (minimum _).trans h₁
  have wide := (minimum _).trans h₂
  have leftDrop := depth_falls (f := finrank ℝ P) (d := finrank ℝ E) base slope
    ((Nat.add_le_add_left h₂ _).trans_eq ranks)
  have rightDrop := depth_falls (f := finrank ℝ Pᗮ) (d := finrank ℝ E) base slope
    (by rw [add_comm]; exact (Nat.add_le_add_right h₁ _).trans_eq ranks)
  have leftPos : 0 < blockDepth u g (finrank ℝ P) := depth_positive base _ _
  have idx := (Nat.mul_lt_mul_of_pos_right (by omega : i+1 < j) pos).trans_le slots
  have d := a.diameter i idx
  have e := a.error i idx
  obtain ⟨p0,p1⟩ := a.range i (by rw [Nat.succ_mul] at idx; omega)
  obtain ⟨A,ac⟩ := p.letters p0 p1
  obtain ⟨B,bc⟩ := q.letters p0 p1
  have width := a.large _ idx
  have c : price t U (a.ρ i) ≤ price t A (a.ρ (i+1)) * price t B (a.ρ (i+1)) :=
    join_cost (by positivity) (by linarith) (by linarith) ac bc
  have fit := variable_saving h₁ h₂ weight
  rw [ranks] at fit
  have hi : ConvexDense n h l (finrank ℝ P + finrank ℝ Pᗮ) (price s U (a.ρ i)) := by
    rw [ranks]
    exact high
  rcases hi.descend big wide (cheap.trans (Nat.mul_le_mul_left _ c))
      fit with left|right
  · exact ⟨P,inferInstance,inferInstance,inferInstance,t,A,_,_,ts.trans sub,by omega,
      by omega,by omega,
      tracks.restrict_block ts ac e,left⟩
  exact ⟨Pᗮ,inferInstance,inferInstance,inferInstance,t,B,_,_,ts.trans sub,by omega,
      by omega,by omega,
    tracks.restrict_block ts bc e,right⟩

end BGT.Gap.Power.Rotations
