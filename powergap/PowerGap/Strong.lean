/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Round
public import PowerGap.Budgets
public import PowerGap.LimitedExpansion
public import PowerGap.DensityBudget

/-! A one-parameter obstruction to a higher absolute exponent. A higher initial entropy also permits a second selection, used only in the supplementary Gaussian argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i : ℕ} {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}

structure Weak (big : 6000001 ≤ t) (i : ℕ) (s : Finset I)
    (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop where
  rank : t^293598 ≤ finrank ℝ E
  room : finrank ℝ E + i*t^280668 ≤ t^300000
  size : 2^(t^587197) ≤ price s U ((weak big).ρ i)
  bits : 2^(2*(finrank ℝ E*t^293598)) ≤ price s U ((weak big).ρ i)
  stop : ¬ Splits (weak big) i s U

theorem select_weak (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^300000) (p : 0 < finrank ℝ E)
    (many : 2^(finrank ℝ E*t^293599) ≤ price s U ((weak big).ρ 0)) :
    ∃ (j : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (u : Finset I) (V : I → (F ≃ₗᵢ[ℝ] F))
      (L R : F →ₗᵢ[ℝ] E), u ⊆ s ∧ Tracks u U V L R ((weak big).δ j) ∧ Weak big j u V := by
  obtain ⟨j,F,f₁,f₂,f₃,u,V,L,R,sub,_,room,tracks,dens,rank,mass,stop⟩ :=
    selection_from_rank (weak big) dim p (Dense.from_rank (pow_add t 300000 293599).le many)
  exact ⟨j,F,f₁,f₂,f₃,u,V,L,R,sub,tracks,large_space big rank (by decide),
    room,massive big mass (by decide),dens.linear_bits big (by decide),stop⟩

end BGT.Gap.Power.Rotations
