/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierDrop
public import PowerGap.EarlyRepeat

/-! Iterated removal with a prescribed previous order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_repeat {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 1164960)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ τ) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖ ≤
      3*(tower t 1164840)⁻¹ + (2/3:ℝ)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0, L.zero_mem, ?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract Qᗮ T).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos t _).le)))
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,_,k,w,y⟩ := tier_drop b c a prev ord cap stable kill spread spread (power_one big _) captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨H,h,d⟩ := ih wn wf ep cost
    refine ⟨L.starProjection T + (2/3:ℝ) • H,
      L.add_mem (starProjection_apply_mem _ _) (L.smul_mem _ h), ?_⟩
    have eq : T - (L.starProjection T + (2/3:ℝ) • H) =
        (T - L.starProjection T - W) - (- (2/3:ℝ)) • ((3/2:ℝ) • W-H) := by module
    rw [eq,first_sub,early_linear]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonpos (by norm_num : -(2/3:ℝ) ≤ 0), pow_succ]
    linarith only [y,d]

end Sketch
end BGT.Gap.Power.Rotations
