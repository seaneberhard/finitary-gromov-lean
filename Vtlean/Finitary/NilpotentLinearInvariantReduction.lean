import Vtlean.Finitary.InvariantActionCoordinates

/-! # The nilpotent invariant-subspace reduction on the original scalar module -/

namespace Vtlean.Finitary

open Matrix

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- Coordinate transport gives the actual invariant-subspace reduction on any
finite-dimensional complex module, retaining the original action. -/
theorem nilpotent_linearAction_exists_proper_invariant_subspace [Group.IsNilpotent G]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (hn : 1 < Module.finrank ℂ V) :
    ∃ (K : Subgroup G) (W : Submodule ℂ V), K.Normal ∧ K.FiniteIndex ∧
      K.index ≤ Module.finrank ℂ V ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      Module.finrank ℂ W < Module.finrank ℂ V ∧
      ∀ g ∈ K, ∀ v ∈ W, ρ g v ∈ W := by
  let b := Module.finBasis ℂ V
  let σ := linearActionCoordinates b ρ
  obtain ⟨K, U, hKnormal, hKindex, hKbound, hUbot, hUtop, hUdim, hstable⟩ :=
    nilpotent_exists_finiteIndex_proper_invariant_subspace hn σ
  let W := U.comap b.equivFun.toLinearMap
  let e : W ≃ₗ[ℂ] U := b.equivFun.ofSubmodule' U
  have hdim : Module.finrank ℂ W < Module.finrank ℂ V := by
    rw [e.finrank_eq]
    exact hUdim
  have hpos : 0 < Module.finrank ℂ W := by
    rw [e.finrank_eq]
    exact Nat.pos_of_ne_zero (fun h => hUbot (Submodule.finrank_eq_zero.mp h))
  have hbot : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    omega
  have htop : W ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hdim
    exact Nat.lt_irrefl _ hdim
  refine ⟨K, W, hKnormal, hKindex, hKbound, hbot, htop, hdim, ?_⟩
  intro g hg v hv
  change b.equivFun (ρ g v) ∈ U
  rw [← linearActionCoordinates_mulVec b ρ]
  exact hstable g hg (b.equivFun v) hv

end Vtlean.Finitary
