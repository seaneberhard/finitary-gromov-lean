/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyDrop

/-! Iterate the low-order contraction, retaining the saving from all subsequent insertions. -/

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

omit [DecidableEq (Rot E)] in
theorem early_linear (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem early_repeat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (small : l*(tower t 1164840)⁻¹ ≤ 1/20)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 1164960) :
    l * ‖firstOp Qᗮ.starProjection T‖ ≤ l * ‖L.starProjection T‖ + 1 + l*(2/3)^q := by
  have p₀ := zero_le_one.trans lp
  induction q generalizing T ε with
  | zero =>
    have s := (first_contract Qᗮ T).trans norm
    rw [pow_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left s p₀,mul_nonneg p₀ (norm_nonneg (L.starProjection T))]
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,h,k,w,y⟩ := early_drop b c a ord stable kill spread wide lp captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    have f := ih wn wf ep cost
    rw [early_linear,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 3/2)] at f
    have i := norm_le_norm_sub_add (firstOp Qᗮ.starProjection T)
      (firstOp Qᗮ.starProjection (L.starProjection T))
    rw [← first_sub] at i
    have j := norm_le_norm_sub_add (firstOp Qᗮ.starProjection (T-L.starProjection T))
      (firstOp Qᗮ.starProjection W)
    rw [← first_sub] at j
    have d := i.trans (add_le_add (j.trans (add_le_add y le_rfl)) (first_contract _ _))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left d p₀,f,h,small]

end Sketch
end BGT.Gap.Power.Rotations
