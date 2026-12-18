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

set_option exponentiation.threshold 1200000

variable {t i : ℕ} {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}

structure Strong (big : 600001 ≤ t) (i : ℕ) (s : Finset I)
    (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop where
  rank : t^281249 ≤ finrank ℝ E
  room : finrank ℝ E + i*t^127800 ≤ t^300000
  size : 2^(t^562499) ≤ price s U ((strong big).ρ i)
  bits : 2^(2*(finrank ℝ E*t^281249)) ≤ price s U ((strong big).ρ i)
  stop : ¬ Splits (strong big) i s U

structure Weak (big : 600001 ≤ t) (i : ℕ) (s : Finset I)
    (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop where
  rank : t^293598 ≤ finrank ℝ E
  room : finrank ℝ E + i*t^280668 ≤ t^300000
  size : 2^(t^587197) ≤ price s U ((weak big).ρ i)
  bits : 2^(2*(finrank ℝ E*t^293598)) ≤ price s U ((weak big).ρ i)
  stop : ¬ Splits (weak big) i s U

theorem select_weak (big : 600001 ≤ t)
    (dim : finrank ℝ E ≤ t^300000) (p : 0 < finrank ℝ E)
    (many : 2^(finrank ℝ E*t^293599) ≤ price s U ((weak big).ρ 0)) :
    ∃ (j : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (u : Finset I) (V : I → (F ≃ₗᵢ[ℝ] F))
      (L R : F →ₗᵢ[ℝ] E), u ⊆ s ∧ Tracks u U V L R ((weak big).δ j) ∧ Weak big j u V := by
  obtain ⟨j,F,f₁,f₂,f₃,u,V,L,R,sub,_,room,tracks,dens,rank,mass,stop⟩ :=
    selection_from_rank (weak big) dim p (Dense.from_rank dim (pow_add t 300000 293599).le many)
  exact ⟨j,F,f₁,f₂,f₃,u,V,L,R,sub,tracks,large_space big rank (by decide),
    room,massive big mass (by decide),dens.linear_bits big (by decide),stop⟩

theorem Strong.weak_block {big : 600001 ≤ t} (a : Strong big i s U)
    (extra : 2^(finrank ℝ E*t^293599) ≤ price s U ((weak big).ρ 0)) :
    ∃ (j : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (u : Finset I) (V : I → (F ≃ₗᵢ[ℝ] F))
      (L R : F →ₗᵢ[ℝ] E), u ⊆ s ∧ Tracks u U V L R ((weak big).δ j) ∧ Weak big j u V := by
  have tp : 0 < t := by omega
  have p := (by positivity : 0 < t^281249).trans_le a.rank
  have room := a.room
  exact select_weak big (by omega) p extra

def Bounded [DecidableEq (E ≃ₗᵢ[ℝ] E)] (big : 600001 ≤ t)
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ q : ℕ, 2*q ≤ 2^(t^260000) → ∀ u ⊆ (relatives s U)^q,
    (∀ X ∈ u, ∀ Y ∈ u, X ≠ Y →
      2*(2*(q:ℝ)*(strong big).δ i + (((2^(t^260000):ℕ):ℝ)^100)⁻¹) < ‖op X-op Y‖) →
    u.card ≤ 2^(t^581254)

/-- All quantifiers are finite-dimensional. This is the remaining
obstruction in the symmetric packing problem. -/
def LargeBlock (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (E ≃ₗᵢ[ℝ] E)) (i : ℕ) (s : Finset I)
    (U : I → (E ≃ₗᵢ[ℝ] E)), Strong big i s U ∧ Bounded big i s U

theorem no_large_block (big : 600001 ≤ t) (h : ¬ LargeBlock t) :
    LimitedExpansion (strong big) (2^(t^260000)) (t^581254) := by
  intro I E f e₁ e₂ e₃ d i s U _ space rank dens mass stop
  have a : Strong big i s U :=
    ⟨large_space big rank (by decide),space,massive big mass (by decide),
      dens.linear_bits big (by decide),stop⟩
  by_contra! no
  refine h ⟨big,I,E,f,e₁,e₂,e₃,d,i,s,U,a,?_⟩
  intro q len u sub sep
  exact le_of_not_gt fun large => by
    obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
    exact (sep X hx Y hy ne).not_ge small

theorem from_blocks (h : ∀ᶠ t : ℕ in atTop, ¬ LargeBlock t) : RotationSaving := by
  apply OneParameter.saving
  obtain ⟨T,H⟩ := eventually_atTop.1 h
  refine ⟨max T 600001,fun t hi => ?_⟩
  obtain ⟨ht,big⟩ := max_le_iff.mp hi
  apply upgrade (r := 290625) (j := 9376) (l := 260000) (by omega)
    (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
  intro u tu F _ _ _ _ A B dim
  have bu := big.trans tu
  exact limited_of_expansion (strong bu) (strong_fine bu) (no_large_block bu (H u (ht.trans tu))) A B dim

universe u

theorem obstruction (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, LargeBlock t :=
  fun h => bad (gain_of_rotations (from_blocks h))

end BGT.Gap.Power.Rotations
