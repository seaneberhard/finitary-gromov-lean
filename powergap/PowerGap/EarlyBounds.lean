/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveScales

/-! Apply the scalar concentration and the filter with the same dimension parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}

structure ArcScale (t e d : ℕ) : Prop where
  lo : 1512395 ≤ e
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  max : d ≤ t^3000001

def openingLength (t : ℕ) := t^762392
def openingPowers (t : ℕ) := t^762393
def openingTrace (t : ℕ) := invPower t 743816

def openDim (e : ℕ) := min 3000001 (max 1514549 (e+1))
def openIndex (e : ℕ) := min 255000 (max 1000 ((min e 3000001-2234500)/2))
def openPrice (e v : ℕ) := openIndex e + 1511999 - 2*v
def openGain (e v : ℕ) := 2*v + 5 - openIndex e
def openStart (e : ℕ) := 2*openIndex e+16

theorem openIndex_range (e : ℕ) : 1000 ≤ openIndex e ∧ openIndex e ≤ 311550 := by
  unfold openIndex
  omega

theorem openStart_range (e : ℕ) : openStart e ≤ 623116 ∧
    (1512395 ≤ e → ((Rotations.splitAt e)+10)+openStart e ≤ e) := by
  have r : e < 1512395 ∨ 2*Rotations.splitAt e ≤ e+1511504 := by rw [splitAt_eq]; omega
  have h : e < 1512395 ∨ Rotations.splitAt e+2046 ≤ e := by rw [splitAt_eq]; omega
  unfold openStart openIndex
  omega

def startRadius (t : ℕ) := (tower t 39)⁻¹
def openingLimit (t : ℕ) := invPower t 1002

abbrev NoStart (t e : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (openIndex e+2))

abbrev SafePair (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) (V : Rot E) :=
  EarlyOrbit D J (arcLength t) (openingPowers t) V

abbrev SafeFamily (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) :=
  EarlyFamily D J (arcLength t) (openingPowers t) S R

theorem two_openingLength (big : 6000001 ≤ t) :
    2*openingLength t ≤ openingPowers t := by
  rw [openingLength,openingPowers,pow_succ' t 762392]
  exact Nat.mul_le_mul_right _ (by omega)

theorem openingLength_pos (big : 6000001 ≤ t) : 0 < openingLength t :=
  pow_pos (by omega) _

theorem openingPowers_two (big : 6000001 ≤ t) : 2 ≤ openingPowers t := by
  have := openingLength_pos big
  exact (show 2 ≤ 2*openingLength t by omega).trans (two_openingLength big)

theorem ArcScale.large (scale : ArcScale t e d) (big : 6000001 ≤ t) : 1024 ≤ d := by
  have a := scale.lo
  exact (le_trans (by omega : 1024 ≤ t) (Nat.le_self_pow (by omega : e ≠ 0) _)).trans scale.lower

end Sketch
end BGT.Gap.Power.Rotations
