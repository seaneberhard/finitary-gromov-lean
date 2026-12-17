/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Sections
public import PowerGap.Grid

/-! The ambient growth of S from a short series in a subquotient.
The ambient marking and the witnesses in the subquotient are independent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
    {S : Finset G} {H : Subgroup G} {C : Finset F} {K : Subgroup F}
    {w r L D : ℕ} {X : ℝ}

/-- Use all the short lifts. No initial symmetry or generation assumption
is needed on C. In particular, its cardinality does not enter the bound. -/
theorem growth_subquotient (s : Alphabet S) (q : H →* F)
    (sh : ∀ y ∈ C, ∃ h : H, h.val ∈ S^w ∧ q h = y)
    (chain : ShortChain (C^L) K) (nv : ¬Virtual K)
    (wp : 2 ≤ w) (lp : 2 ≤ L) (big : 400 ≤ X) (low : X * L ≤ r)
    (room : w*r+1 ≤ D) :
    X * (log X)^2 ≤ 1254400 * (log (((S^D).card:ℝ) / S.card))^3 := by
  classical
  let A := ((S^w).subtype (· ∈ H)).image q
  have spec {y : F} : y ∈ A ↔ ∃ h : H, h.val ∈ S^w ∧ q h = y := by
    simp only [A,mem_image,mem_subtype]
  have a : Alphabet A := by
    refine ⟨spec.mpr ⟨1,one_mem_pow s.unit,map_one q⟩,?_⟩
    intro y hy
    obtain ⟨h,hh,rfl⟩ := spec.mp hy
    exact spec.mpr ⟨h⁻¹,(s.power w).inv _ hh,map_inv q h⟩
  have c : C ⊆ A := fun _ hy => spec.mpr (sh _ hy)
  have bound := growth_short_series (chain.mono (pow_subset_pow_left c)) a lp nv big low
  have cost : mass A r ≤ mass S D :=
    mass_section s q a (fun _ hy => spec.mp hy)
      (fun h hh => spec.mpr ⟨h,s.pad hh wp,rfl⟩) room
  have rp : 1 ≤ r := by
    have l : (2:ℝ) ≤ L := by exact_mod_cast lp
    have t : (1:ℝ) ≤ r := by nlinarith
    exact_mod_cast t
  have pos := mass_min a rp
  rw [mass_eq a,mass_eq s] at cost
  rw [mass_eq a] at pos
  exact bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num))

end BGT.Gap.Power
