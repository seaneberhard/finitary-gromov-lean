/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningFamily

/-! Test the terminal mesh itself. Either it yields a better opening or its tensor screen pays the telescope. -/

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

theorem terminal_trace_budget (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (T : Finset (Rot E)) (safe : SafeFamily t D J T id)
    (thin : ThinFamily T id J)
    (hlo : 3 ≤ k) (hhi : k ≤ 2000000) (fit : 2+(k+762393+19) ≤ j)
    (cap : j+5 ≤ 766390+k) (lim : j ≤ min (e+1) 3000001) (top : i+2 ≤ 743816)
    (ang : min (e+1) 3000001 < j+(i+i))
    (bad : ∀ x ∈ T, ∀ y ∈ T, invPower t (i+2) ≤ |tau (op (x⁻¹*y))| → ¬ RawOpening t J (x⁻¹*y)) :
    T.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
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
    hlo hhi
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 766390)
    (by decide : 766390 < 766391)
  have deg := degree_price big (show openingPowers t ≤ t^762393 from le_rfl) (finrank ℝ E) k
  have decay : (tower t 766390)⁻¹^(finrank ℝ E*t^k) ≤
      invPower t (i+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at (a := k) big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T id safe thin (fun x => point x)
    (fun x _ => point_unit _) scale.max size
    fit lim (min_le_right _ _) ang
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op (x⁻¹*y))| ≤ invPower t (i+2)
  · exact Or.inl low
  have large : openingTrace t ≤ |tau (op (x⁻¹*y))| :=
    (invPower_mono big top).trans (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (safe x hx y hy) big b large).resolve_left
    (bad x hx y hy (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations
