/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeAdvance

/-! Iterate preliminary intervals until the original mean threshold is within budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

theorem first_fits (big : 6000001 ≤ t) (p : v ≤ 690016) :
    0+(2*v+1)*t^909501 ≤ t^909502 := by
  rw [zero_add,pow_succ' t 909501]
  exact Nat.mul_le_mul_right _ (by omega)

theorem next_fits {r : ℕ} (le : r < v)
    (fit : n+(2*v+1)*t^909501 ≤ t^909502) :
    nextOpening t n+(2*r+1)*t^909501 ≤ t^909502 := by
  unfold nextOpening
  rw [add_assoc,← add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2+(2*r+1) ≤ 2*v+1)) _).trans fit

theorem Design.least_opening (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ n, n+t^909501 ≤ t^909502 ∧ ∃ W ∈ (relatives S R)^orbitLength t q n,
      2*(openIndex e+2)+1619999 ≤ e+34 ∧ OpeningWord t (openIndex e+2) J W := by
  let good (v : ℕ) := openIndex e+2 ≤ v ∧ 2*v+1619999 ≤ e+34 ∧
    ∃ n, n+(2*v+1)*t^909501 ≤ t^909502 ∧
      ∃ W ∈ (relatives S R)^orbitLength t q n, OpeningWord t v J W
  have ex : ∃ v, good v := by
    obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
    exact ⟨v,lo,sharp,0,first_fits big start.hi,W,w,start⟩
  let u := Nat.find ex
  obtain ⟨lo,sharp,z,fit,W,w,start⟩ : good u := Nat.find_spec ex
  rcases lo.eq_or_lt with eq|hi
  · have a := Nat.le_mul_of_pos_left (t^909501) (Nat.succ_pos (2*u))
    rw [eq]
    exact ⟨z,(Nat.add_le_add_left a _).trans fit,W,w,sharp,start⟩
  have cap : nextOpening t z ≤ t^909502 := by
    unfold nextOpening
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*u+1)) _).trans fit
  obtain ⟨Y,y,r,l,h,s⟩ := d.preliminary_advance scale p none w hi sharp start cap
  have gr : good r := ⟨l,by omega,_,next_fits h fit,Y,y,s⟩
  exact (h.not_ge (Nat.find_min' ex gr)).elim

theorem Design.second_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 690016 ∧ 2*v+1619999 ≤ e+34 ∧ ∃ j < t^909502, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  obtain ⟨z,fit,W,w,sharp,start⟩ := d.least_opening scale p none
  have fee := bridge_fee (v := openIndex e+2) le_rfl start.hi sharp
  have eq : bridgeIndex e (openIndex e+2) = openIndex e := by unfold bridgeIndex; omega
  rw [eq] at fee
  obtain ⟨j,step,b,c,o,_,card,y⟩ := d.preliminary scale p none w le_rfl sharp start
    fit le_rfl (by omega) (by omega) fee
  exact ⟨_,le_rfl,start.hi,sharp,j,step.trans_le fit,b,c,o,card,y⟩

end Sketch
end BGT.Gap.Power.Rotations
