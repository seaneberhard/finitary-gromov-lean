/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldEnd
public import PowerGap.FrontUpperFieldEnd
public import PowerGap.FrontThirdFieldEnd
public import PowerGap.FrontFourthFieldEnd
public import PowerGap.FrontFifthFieldEnd
public import PowerGap.FrontSixthFieldEnd
public import PowerGap.FrontSixthReduce

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Six block sizes suffice for packing at dimension to size-exponent ratio 7/3. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem sixth_packing (old : Earlier u) (cp : Prior r 1506598 4506600)
    (g : ProbeSpace t) (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t)
    (base : divisorBase ≤ t) (a : u ≤ t) (b : r ≤ t) : GoalTen t := by
  by_contra bad
  rcases sixth_reduction old cp big limit a b bad with case0|case1|case2|case3|case4|case5
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case0.scalar
    exact FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case1.scalar
    exact Upper.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case2.scalar
    exact Third.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case3.scalar
    exact Fourth.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case4.scalar
    exact Fifth.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case5.scalar
    exact Sixth.FieldData.false_of_prior z g base old a cp b

theorem sixth_above (old : Earlier u) (cp : Prior r 1506598 4506600) :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T, GoalTen t := by
  obtain ⟨C,c⟩ := probe_cutoff
  let T := max 120000000 (max C (max (2^(2^64)) (max divisorBase (max u r))))
  refine ⟨T,le_max_left _ _,?_⟩
  intro t h
  obtain ⟨v,h⟩ := max_le_iff.mp h
  obtain ⟨w,h⟩ := max_le_iff.mp h
  obtain ⟨l,h⟩ := max_le_iff.mp h
  obtain ⟨e,h⟩ := max_le_iff.mp h
  obtain ⟨f,g⟩ := max_le_iff.mp h
  exact sixth_packing old cp (c _ w) v l e f g

end

end Front
end BGT.Gap.Power.Rotations
