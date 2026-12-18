/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenCard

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

set_option exponentiation.threshold 1200000
variable {t e d f i L : ℕ} {big : 600001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.Sketch.Spectrum

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (many : 2^(finrank ℝ E*t^236237) < price S R δ) :
    ∃ V ∈ relatives S R, RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply p.thin (j := 236232) big scale s b le (by decide)
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^300000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^84999 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 85001 ≤ 151200) (by decide)
    (show 4 ≤ (e-150540)/2 by have l := scale.lo; omega) (by decide : 3 < 85139)
    (by decide : 85139 < 85140)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^84901 from le_rfl) (finrank ℝ E) 151200
  have decay : (tower t 85139)⁻¹^(finrank ℝ E*t^151200) ≤
      invPower t (31888+1)^(finrank ℝ E*t^236232) := by
    refine le_trans ?_ (resonance_decay big (scale.large big) (by decide) (by decide))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := 31888) (j := 236232) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(151200+84901+19) ≤ 236232) (by decide) (by decide) (by decide)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ openingTrace t
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b (not_le.mp low).le).resolve_left
    (bad _ present))

end Sketch
end BGT.Gap.Power.Rotations
