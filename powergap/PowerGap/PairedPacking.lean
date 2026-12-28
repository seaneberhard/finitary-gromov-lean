/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldEnd
public import PowerGap.FrontTwentySecondFieldEnd
public import PowerGap.FrontTwentyThirdFieldEnd
public import PowerGap.FrontTwentyFourthFieldEnd
public import PowerGap.FrontTwentyFifthFieldEnd
public import PowerGap.FrontTwentySixthFieldEnd
public import PowerGap.PairedReduce

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Arbitrary centres suffice for the product cover. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem paired_packing (old : Earlier u) (cp : Prior r 1176471 4176495)
    (g : ProbeSpace t) (xp : TwoWindow.Scale t x) (ty : t ≤ y)
    (base : divisorBase ≤ t) (a : u ≤ t) (b : r ≤ t) :
    CoveredProducts (2^(t^27187999)) (t^70688800) (2^(y^97876800)) (y^97877312) := by
  intro F _ _ _ _ G W dim num packed cover
  by_contra! high
  rcases paired_reduction old cp xp ty a b dim high num packed cover with case0|case1|case2|case3|case4
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case0.scalar
    exact TwentySecond.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case1.scalar
    exact TwentyThird.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case2.scalar
    exact TwentyFourth.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case3.scalar
    exact TwentyFifth.FieldData.false_of_prior z g base old a cp b
  · obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,z⟩ := case4.scalar
    exact TwentySixth.FieldData.false_of_prior z g base old a cp b

theorem paired_above (old : Earlier u) (cp : Prior r 1176471 4176495) (huge : 2^100000 ≤ k) :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, ∀ y ≥ t,
      CoveredProducts (2^(t^27187999)) (t^70688800) (2^(y^97876800)) (y^97877312) := by
  obtain ⟨C,c⟩ := probe_cutoff
  let T := max 2000000000 (max C (max (2^k) (max divisorBase (max u r))))
  refine ⟨T,le_max_left _ _,?_⟩
  intro t h y ty
  obtain ⟨v,h⟩ := max_le_iff.mp h
  obtain ⟨w,h⟩ := max_le_iff.mp h
  obtain ⟨l,h⟩ := max_le_iff.mp h
  obtain ⟨e,h⟩ := max_le_iff.mp h
  obtain ⟨f,g⟩ := max_le_iff.mp h
  obtain ⟨x,xp⟩ := TwoWindow.make_scale v l huge
  exact paired_packing old cp (c _ w) xp ty e f g

end

end Front
end BGT.Gap.Power.Rotations
