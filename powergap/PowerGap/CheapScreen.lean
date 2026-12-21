/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenCard
public import PowerGap.GapFilter

/-! Order-two resonance filtering in a lower-dimensional projection, with a polynomial smaller than the singular minor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

open BGT.Gap.Power.Rotations.Sketch.Spectrum
variable [Nontrivial E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem screen_arithmetic_CheapScreen {e : ℕ} (lo : 1619995 ≤ e) :
    4 ≤ (e - (Rotations.splitAt e + 10)) / 2 := by
  unfold Rotations.splitAt
  split <;> omega

theorem SafeFamily.cheap_count (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (smin : 1 ≤ i) (smax : i ≤ 3000001)
    (cap : j+5 ≤ 912360+709200) (room : 709222 ≤ j)
    (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (lo : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i-1+(i-1)))
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (close : ∀ x ∈ S, ∀ y ∈ S,
      |⟪v x,v y⟫| ≤ |tau (op ((R x)⁻¹*R y))| + 8*invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (by decide : 0 < 2)
    (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide : 908461 ≠ 0) _))
    (by decide : 3 ≤ 709200) (by decide)
    (screen_arithmetic_CheapScreen scale.lo) (by decide : 3 < 912360)
    (by decide : 912360 < 912361)
  have safe : EarlyFamily D J (arcLength t) 2 S R := by
    intro x hx y hy
    have u := p x hx y hy
    exact ⟨u.central,fun k hk => u.powers k (hk.trans (Nat.mul_le_mul_right _ (openingPowers_two big)))⟩
  have deg := degree_price big (show 2 ≤ t^1 by rw [pow_one]; omega) (finrank ℝ E) 709200
  have decay : (tower t 912360)⁻¹^(finrank ℝ E*t^709200) ≤
      invPower t (i-1+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i-1) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) S R safe thin v unit scale.max size
    (by omega : 2+(709200+1+19) ≤ j) lo hi angle deg decay ?_
  intro x hx y hy ne
  have m := EarlyOrbit.mem (safe x hx y hy) (by decide) (arcLength_pos t)
  rcases le_or_gt (bias J (((R x)⁻¹*R y)^2)) (1/100) with a|a
  · have u := b.low m (thin x hx y hy ne) a
    have y₀ := (Complex.abs_re_le_norm (ctau J (op ((R x)⁻¹*R y)))).trans u
    rw [show i-1+2=i+1 by omega]
    exact Or.inl ((close x hx y hy).trans ((add_le_add y₀ le_rfl).trans (gap_room big i)))
  exact Or.inr ⟨2,mem_Icc.mpr ⟨by decide,le_rfl⟩,a⟩

end Sketch
end BGT.Gap.Power.Rotations
