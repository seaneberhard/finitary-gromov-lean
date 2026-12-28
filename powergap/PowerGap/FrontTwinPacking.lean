/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldEnd
public import PowerGap.FrontUpperFieldEnd
public import PowerGap.FrontTwinReduce

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! The two scalar obstructions yield packing at dimension to length ratio 11/5. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem twin_packing (old : Earlier u) (cp : Prior r 1506598 4506600)
    (g : ProbeSpace t) (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t)
    (base : divisorBase ≤ t) (a : u ≤ t) (b : r ≤ t) : Goal11 t := by
  by_contra bad
  rcases twin_reduction old cp big limit a b bad with low|high
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := low.scalar
    exact z.false_of_prior g base old a cp b
  obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := high.scalar
  exact Upper.FieldData.false_of_prior z g base old a cp b

theorem twin_above (old : Earlier u) (cp : Prior r 1506598 4506600) :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T, Goal11 t := by
  obtain ⟨C,c⟩ := probe_cutoff
  let T := max 120000000 (max C (max (2^(2^64)) (max divisorBase (max u r))))
  refine ⟨T,le_max_left _ _,?_⟩
  intro t h
  obtain ⟨v,h⟩ := max_le_iff.mp h
  obtain ⟨w,h⟩ := max_le_iff.mp h
  obtain ⟨l,h⟩ := max_le_iff.mp h
  obtain ⟨e,h⟩ := max_le_iff.mp h
  obtain ⟨f,g⟩ := max_le_iff.mp h
  exact twin_packing old cp (c _ w) v l e f g

end

end Front
end BGT.Gap.Power.Rotations
