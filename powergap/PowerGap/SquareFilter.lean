/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! Only the square resonance is needed after projection to a small subspace. -/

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
variable [Nontrivial E]

theorem SafePair.square_filter (p : SafePair t D J V) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (lo : bias J V ≤ 1/100)
    (tr : openingLimit t < |tau (op V)|) (fit : j ≤ 231600) :
    |angleFilter (2*t^162150) 2 V| ≤ invPower t 22961^(finrank ℝ E*t^j) := by
  have up : |tau (op V)| ≤ bias J V := Complex.abs_re_le_norm (ctau J (op V))
  have a := openingPowers_two big
  have v := EarlyOrbit.mem p (by omega : 0 < openingPowers t) (arcLength_pos t)
  have hi : 1/100 < bias J (V^2) := by
    by_contra! small
    exact tr.not_ge (up.trans (b.low v lo small))
  exact p.decay big scale s b hi lo (by decide) a
    ((invPower_mono big (by decide : 22970 ≤ 34215)).trans tr.le) fit (by decide)

omit [Nontrivial E] in
theorem square_filter_room (big : 600001 ≤ t) :
    openingLimit t+8*openingLimit t ≤ invPower t 22961 := by
  unfold openingLimit
  linarith only [invPower_gain big (by decide : 22961 < 22970) (by norm_num : (9:ℝ) ≤ 600001)]

omit [Nontrivial E] in
theorem openingLimit_tiny (big : 600001 ≤ t) : 2*openingLimit t < 1 := by
  unfold openingLimit
  linarith only [invPower_tiny big (by decide : 1 ≤ 22970)]

end Sketch
end BGT.Gap.Power.Rotations
