/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWavePeaks

/-! Exact restriction to one invariant angle band. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}


omit [FiniteDimensional ℝ E] in
theorem shadow_zero {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) (v : P) :
    (Y^i) v = (↑((V^i) v) : E) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have a := x v
    rw [zero_mul] at a
    replace a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
    rw [pow_succ,pow_succ]
    change (Y^i) (Y (P.subtypeₗᵢ v)) = _
    rw [a]
    exact ih (V v)

theorem shadow_realTr {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) :
    realTr (P.starProjection*op (Y^i)) = realTr (op (V^i)) := by
  let L := P.orthogonalProjectionOnto.comp (op (Y^i))
  have w : L.comp P.subtypeL = op (V^i) := by
    ext v
    change (P.orthogonalProjectionOnto ((Y^i) v) : E) = (↑((V^i) v) : E)
    rw [shadow_zero x i]
    exact starProjection_eq_self_iff.mpr ((V^i) v).prop
  exact (realTr_rect P.subtypeL L).trans (congrArg realTr w)

theorem band_exact (p : 0 < dR E) (Y : Rot E) (b : Set ℝ) :
    ∃ V : Rot (bandSpace Y b), Shadows (bandSpace Y b).subtypeₗᵢ Y V 0 := by
  have a := band_comm p (X := Y) (Y := Y) (δ := 0) (by simp [commError]) b
  rw [mul_zero] at a
  simpa only [mul_zero] using band_correct a (by norm_num)

end Front
end BGT.Gap.Power.Rotations
