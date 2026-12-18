/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcCosts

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

set_option exponentiation.threshold 1200000
variable {t e d f i L : ℕ} {big : 600001 ≤ t}

structure ArcScale (t e d : ℕ) : Prop where
  lo : 236997 ≤ e
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  max : d ≤ t^300000

def openingLength (t : ℕ) := t^63800
def openingPowers (t : ℕ) := t^63801
def openingTrace (t : ℕ) := invPower t 31515
def openingLimit (t : ℕ) := invPower t 22822

abbrev NoStart (t e : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (openingLimit t)

abbrev SafePair (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) (V : Rot E) :=
  EarlyOrbit D J (arcLength t) (openingPowers t) V

abbrev SafeFamily (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) :=
  EarlyFamily D J (arcLength t) (openingPowers t) S R

theorem two_openingLength (big : 600001 ≤ t) :
    2*openingLength t ≤ openingPowers t := by
  rw [openingLength,openingPowers,pow_succ' t 63800]
  exact Nat.mul_le_mul_right _ (by omega)

theorem openingLength_pos (big : 600001 ≤ t) : 0 < openingLength t :=
  pow_pos (by omega) _

theorem openingPowers_two (big : 600001 ≤ t) : 2 ≤ openingPowers t := by
  have := openingLength_pos big
  exact (show 2 ≤ 2*openingLength t by omega).trans (two_openingLength big)

theorem ArcScale.room (scale : ArcScale t e d) (big : 600001 ≤ t) :
    1024*t^151200 ≤ d := arcThreshold_space big scale.lo scale.lower

theorem ArcScale.large (scale : ArcScale t e d) (big : 600001 ≤ t) :
    1024 ≤ d :=
  (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) _)).trans (scale.room big)

variable [Nontrivial E]

omit [Finite I] in
theorem SafePair.decay (p : SafePair t D J V) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (hi : 1/100 < bias J (V^q)) (lo : bias J V ≤ 1/100)
    (pq : 0 < q) (lim : q ≤ openingPowers t)
    (tr : openingTrace t ≤ |tau (op V)|)
    (cap : j ≤ 237000) (ip : i ≤ 300000) :
    |angleFilter (2*t^151200) q V| ≤ invPower t i^(finrank ℝ E*t^j) := by
  refine (EarlyOrbit.kill p s b hi lo (arcLength_pos t) pq lim
    (invPower_pos big _) tr (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    (arcThreshold_gap big scale.lo) (arcThreshold_few big scale.lo scale.upto)
    (scale.room big) (Nat.mul_div_le _ _) (inv_nonneg.mpr (tower_pos _ _).le)
    (inv_le_one_of_one_le₀ (tower_one _ _)) (resonance_room big)).trans ?_
  exact resonance_decay big (scale.large big) cap ip

theorem SafeFamily.thin (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (le : startRadius t ≤ δ) (room : 169203 ≤ j+4)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) := by
  exact (EarlyFamily.cluster p s b (arcLength_pos t) (lt_of_lt_of_le (by decide : 0 < 2)
    (openingPowers_two big)) (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    (arcThreshold_few big scale.lo scale.upto) (inv_pos.mpr (tower_pos _ _))
    (arcRadius_room big) (arcRadius_fit big) ((arcRadius_small big).trans le) cap).trans
      (arc_total big (finrank_pos (R := ℝ) (M := E)) room)

end Sketch
end BGT.Gap.Power.Rotations
