/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenCard
public import PowerGap.CommonBudget

/-! A large separated family yields a relative word with a nonnegligible trace and simultaneous cancellation for a whole initial interval. -/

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
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.Sketch.Spectrum

def openingAngle (e : ℕ) := min 743814 ((e+30-1512399)/2)

theorem screen_arithmetic_OpeningFamily {e : ℕ} (lo : 1512395 ≤ e) :
    4 ≤ (e - (Rotations.splitAt e + 10)) / 2 := by
  unfold Rotations.splitAt
  split <;> omega

theorem opening_angle_bound (e : ℕ) :
    min (e+1) 3000001 < 1512381+(openingAngle e+openingAngle e) := by
  unfold openingAngle
  have u := Nat.min_le_right (e+1) 3000001
  have l := Nat.min_le_left (e+1) 3000001
  rcases le_total 743814 ((e+30-1512399)/2) with h|h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt u (by decide)
  · rw [min_eq_right h]
    exact lt_of_le_of_lt l (by omega)

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (guard : Common t D J S R) (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (high : 1514378 ≤ e) (many : 2^(finrank ℝ E*t^1512386) < price S R δ) :
    ∃ V ∈ relatives S R, invPower t (openingAngle e+2) ≤ |tau (op V)| ∧ RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply guard.thin (j := 1512381) big scale s b le (by clear * - high; rw [Rotations.splitAt_eq]; omega)
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 3000001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^762491 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 748200) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 766390)
    (by decide : 766390 < 766391)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^762393 from le_rfl) (finrank ℝ E) 748200
  have decay : (tower t 766390)⁻¹^(finrank ℝ E*t^748200) ≤
      invPower t (openingAngle e+1)^(finrank ℝ E*t^1512381) := by
    refine le_trans ?_ (resonance_decay_at (a := 748200) big (scale.large big) (by decide) (by unfold openingAngle; omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := openingAngle e) (j := 1512381) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(748200+762393+19) ≤ 1512381) (by omega) (by omega)
    (opening_angle_bound e)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ invPower t (openingAngle e+2)
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  have large : openingTrace t ≤ |tau (op ((R x)⁻¹*R y))| :=
    (invPower_mono big (by unfold openingAngle; omega : openingAngle e+2 ≤ 743816)).trans
      (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b large).resolve_left
    (bad _ present (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations
