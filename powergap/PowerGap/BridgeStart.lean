/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeLength
public import PowerGap.BridgePair
public import PowerGap.BridgeCount

/-! Restore a tested opening word from the first interval, preserving the improved trace exponent. -/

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

theorem bridge_start (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K) (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (step : j < n+t^849501) (fit : nextOpening t n ≤ t^849502) (o : ArcOrbit (relatives S R) t q j P b c)
    (thin : ∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k ≤ finrank ℝ E*t^1577799)
    (hi : invPower t z ≤ meanScore a) (lo : openIndex e+1 ≤ z) (modest : z ≤ 605000) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ v, openIndex e+2 ≤ v ∧
      v ≤ z+1 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (y : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub y))
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun U u V y => Ready.opening_safe p (mem U u V y) (first_short q step (by unfold nextOpening at fit; omega))
  obtain ⟨U,u,V,y,trace,raw⟩ := bridge_pair big scale p.units none safe
    (fun X x Y y => thin X (sub x) Y (sub y)) ne hi (by omega)
    (bridge_size p d o price budget modest)
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) (mem U u V y)
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (middle_room big q step)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ z+1) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,cap,g⟩

end Sketch
end BGT.Gap.Power.Rotations
