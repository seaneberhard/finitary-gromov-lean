/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OneRemoval

/-! Iterate the contraction and control the absolute error and the fixation cost separately. -/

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
theorem first_scalar (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem repeat_removal (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 1164959) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*(tower t 1164840)⁻¹ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)))
  | succ q ih =>
    let B := tower t 5
    have bigB : 3 ≤ B := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have dp := inv_nonneg.mpr (tower_pos t 1164840).le
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := one_removal b c a prep ord stable kill spread captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L.add_mem h (L.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B^q*(B*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

theorem removal_total (big : 6000001 ≤ t) :
    (tower t 5)^(2*t^1164840) ≤ tower t 1164846 := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    (pow_succ' t (5+1164840)).symm.le)

theorem removal_rem (t : ℕ) : (2/3:ℝ)^(2*t^1164840) ≤ (tower t 1164840)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem approximation (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 1164846 * ε ≤ blockTrack t i h*tower t 1164959) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H (tower t 1164846*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 4*(tower t 1164840)⁻¹ := by
  have f := mul_le_mul_of_nonneg_right (removal_total big) p
  obtain ⟨H,m,n,u,w⟩ := repeat_removal b c a prep ord stable kill spread captures norm fix p _ (f.trans cost)
  exact ⟨H,m,n,fun V hV => (u V hV).trans f,by linarith only [w,removal_rem t]⟩

end Sketch
end BGT.Gap.Power.Rotations
