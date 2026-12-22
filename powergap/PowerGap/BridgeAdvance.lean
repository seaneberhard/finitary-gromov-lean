/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeOrbit
public import PowerGap.BridgeStart
public import PowerGap.ArcPath

/-! The first interval may pay a larger mean exponent. A Ramsey argument returns the gain as a new trace. -/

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

def bridgeIndex (e v : ℕ) := max (openIndex e) (min (v-2) 605000)
def bridgeGain (e v : ℕ) := 2*v+5-bridgeIndex e v

theorem bridge_last (e : ℕ) :
    min (2*e+55) 4578005 ≤ e+windowPrice (openIndex e) (openIndex e+2)+849501 := by
  unfold windowPrice openIndex
  omega

theorem bridge_screen_fee (lo : openIndex e+2 < v) (top : v ≤ 711016)
    (short : ¬ min (2*e+55) 4578005 ≤ e+windowPrice (bridgeIndex e v) v+849501) :
    e ≤ 2670000+2*v ∧ e-2*v+40+4 ≤ windowPrice (bridgeIndex e v) v-1+849501 := by
  unfold windowPrice bridgeIndex at *
  omega

theorem bridge_charge (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : openIndex e+2 ≤ v) (top : v ≤ 711016) :
    charges t (2*(d*t^(windowPrice (bridgeIndex e v) v))) (rounds t (bridgeGain e v))
        ≤ d*t^1577799 := by
  have fit : (bridgeGain e v+42)*8000 ≤ (bridgeGain e v+191)*7999 := by
    unfold bridgeGain bridgeIndex
    omega
  exact (Nat.le_add_right _ _).trans (charge_budget big dp
    (by unfold windowPrice; omega) (by unfold windowPrice bridgeGain bridgeIndex; omega)
    le_rfl fit)

theorem Design.preliminary_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (w : W ∈ (relatives S R)^orbitLength t q n)
    (lo : openIndex e+2 < v) (sharp : 2*v+1577999 ≤ e+34) (start : OpeningWord t v J W)
    (fit : nextOpening t n ≤ t^849502) :
    ∃ W' ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W' := by
  let := Ready.nontrivial p
  have top := start.hi
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have first : n+t^849501 ≤ t^849502 := by unfold nextOpening at fit; omega
  by_contra bad
  have fee (a : Finset (Rot E)) (m : Mesh J ((relatives S R)^orbitLength t q (n+t^849501)) a) :
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice (bridgeIndex e v) v-1)*t^849501) := by
    by_cases ok : min (2*e+55) 4578005 ≤ e+windowPrice (bridgeIndex e v) v+849501
    · have room := first.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 849502 ≤ 852650))
      exact d.terminal_crude p scale ok room m
    obtain ⟨small,pay⟩ := bridge_screen_fee lo top ok
    refine (Ready.terminal_screen p scale none fit lo top sharp small bad m).trans ?_
    rw [mul_assoc,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) pay))
  obtain ⟨j,step,b,c,o,thin,card,y⟩ := d.preliminary scale p none w lo.le sharp start first
    (by unfold bridgeIndex; omega) (by unfold bridgeIndex; omega)
    (by unfold bridgeIndex; omega) fee
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.splitAt e)+(v+4) < e := by have := window_split scale.lo; omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  have high : openIndex e+1 ≤ bridgeIndex e v := le_trans (by omega : openIndex e+1 ≤ min (v-2) 605000) (le_max_right _ _)
  have base : 3 ≤ bridgeIndex e v := by omega
  have limit : bridgeIndex e v ≤ 605000 := by
    exact max_le (by omega) (min_le_right _ _)
  have small : bridgeIndex e v+1 < v := by
    have h : bridgeIndex e v ≤ v-2 := max_le (by omega) (min_le_left _ _)
    omega
  have pre : v+v+1 ≤ bridgeGain e v+bridgeIndex e v := by unfold bridgeGain; omega
  obtain ⟨f,r,n,cost,z⟩ := arc_finish (r := bridgeGain e v) (ℓ := bridgeIndex e v) p d
    (P := P) rfl o card base pp (by omega) y pre
  obtain ⟨W',w',v',l,h,g⟩ := bridge_start p d arc none step fit
    o thin r n cost (bridge_charge big finrank_pos lo.le top) z
    high limit
  clear cost card
  exact bad ⟨_,w',v',l,h.trans_lt small,g⟩

end Sketch
end BGT.Gap.Power.Rotations
