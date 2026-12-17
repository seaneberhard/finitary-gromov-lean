/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.GapLeibniz

/-! Only two consecutive layers are required for stabilization. Their
centrality forces the second derived subgroup to be perfect. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

/-- Apply the three subgroups lemma to H, H, H'. -/
theorem two_layers (H : Subgroup G) [H.Normal]
    (one : ⁅H,⁅H,H⁆⁆ ≤ ⁅⁅H,H⁆,⁅H,H⁆⁆)
    (two : ⁅H,⁅⁅H,H⁆,⁅H,H⁆⁆⁆ ≤ ⁅⁅⁅H,H⁆,⁅H,H⁆⁆,⁅⁅H,H⁆,⁅H,H⁆⁆⁆) :
    ⁅⁅⁅H,H⁆,⁅H,H⁆⁆,⁅⁅H,H⁆,⁅H,H⁆⁆⁆ = ⁅⁅H,H⁆,⁅H,H⁆⁆ := by
  have small := (commutator_mono (le_refl H) one).trans two
  refine le_antisymm (commutator_le_self _) ((leibniz H H ⁅H,H⁆).trans (sup_le ?_ small))
  rwa [commutator_comm]

/-- The two hypotheses concern the first and the second derived groups
of the group acting by conjugation. -/
theorem two_layers_at (c : ℕ)
    (one : ⁅Subgroup.derivedSeries G c, Subgroup.derivedSeries G (c+1)⁆ ≤
      Subgroup.derivedSeries G (c+2))
    (two : ⁅Subgroup.derivedSeries G c, Subgroup.derivedSeries G (c+2)⁆ ≤
      Subgroup.derivedSeries G (c+3)) :
    Subgroup.derivedSeries G (c+3) = Subgroup.derivedSeries G (c+2) :=
  two_layers _ one two

end BGT.Gap.Power
