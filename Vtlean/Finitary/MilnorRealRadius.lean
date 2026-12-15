import Vtlean.Finitary.MilnorDerived
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! # Real-radius formulations of the generalized Milnor lemmas -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Real radii use the actual floored word balls; the original real radius budget
suffices for the integer cube argument. -/
theorem generalized_milnor_real_radius (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R : ℝ} {m : ℕ} (hL : 0 ≤ L) (hT : T ⊆ (wordBall S ⌊L⌋₊ : Set G))
    (hrad : (m : ℝ) * ((m : ℝ) + L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) :
    ∃ U : Finset G, (U : Set G) = boundedConjugates S T (m - 1) ∧
      Subgroup.closure (U : Set G) = Subgroup.normalClosure T ∧
      U ⊆ wordBall S ⌊2 * (m : ℝ) + L⌋₊ := by
  have hfloor := Nat.floor_le hL
  have hrad' : m * (m + ⌊L⌋₊ + 1) ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨U, hU, hgenU, hball⟩ := generalized_milnor_finite_generators S T hsym hgen hT hrad' hvol
  refine ⟨U, hU, hgenU, fun x hx => wordBall_mono S ?_ (hball hx)⟩
  apply le_trans (show ⌊L⌋₊ + 2 * (m - 1) ≤ ⌊L⌋₊ + 2 * m by omega)
  apply Nat.le_floor
  push_cast
  linarith

/-- The derived-subgroup specialization with the manuscript's real radius budget. -/
theorem generalized_milnor_derived_real_radius (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R : ℝ} {m : ℕ} (hrad : (m : ℝ) * ((m : ℝ) + 5) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) :
    ∃ U : Finset G, (U : Set G) = boundedConjugates S (generatorCommutators S) (m - 1) ∧
      Subgroup.closure (U : Set G) = commutator G ∧ U ⊆ wordBall S (2 * m + 2) := by
  apply generalized_milnor_derived S hsym hgen (R := ⌊R⌋₊) (m := m) ?_ hvol
  apply Nat.le_floor
  exact_mod_cast hrad

end Vtlean.Finitary
