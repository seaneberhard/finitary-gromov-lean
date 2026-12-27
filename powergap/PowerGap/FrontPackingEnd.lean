/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldEnd

/-! Packing at dimension to length ratio 15/7 from two previous product estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem packing_of_prior (old : Earlier u) (cp : Prior r 1506598 4506600)
    (g : ProbeSpace t) (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t)
    (base : divisorBase ≤ t) (a : u ≤ t) (b : r ≤ t) : Goal15 t := by
  by_contra bad
  obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := next_field old cp big limit a b bad
  exact z.false_of_prior g base old a cp b

theorem packing_above (old : Earlier u) (cp : Prior r 1506598 4506600) :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T, Goal15 t := by
  obtain ⟨C,c⟩ := probe_cutoff
  let T := max 120000000 (max C (max (2^(2^64)) (max divisorBase (max u r))))
  refine ⟨T,le_max_left _ _,?_⟩
  intro t h
  obtain ⟨v,h⟩ := max_le_iff.mp h
  obtain ⟨w,h⟩ := max_le_iff.mp h
  obtain ⟨l,h⟩ := max_le_iff.mp h
  obtain ⟨e,h⟩ := max_le_iff.mp h
  obtain ⟨f,g⟩ := max_le_iff.mp h
  exact packing_of_prior old cp (c _ w) v l e f g

end Front
end BGT.Gap.Power.Rotations
