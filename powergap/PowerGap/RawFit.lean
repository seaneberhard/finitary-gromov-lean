/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceFit

/-! Uniformity in the adjusted block forces a flat first marginal to be close to the normalized identity, including all exceptional rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {E L : Type} [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}
  {J K D : E →L[ℝ] E}

theorem scalar_cut (a : Ready big i h s U J K)
    (symm : D.toLinearMap.IsSymmetric)
    (fixed : Fixed (relatives s U) id D (blockTrack t i h*tower t 1164960)) :
    ∃ (θ : ℝ) (P : Submodule ℝ E), |θ| ≤ ‖D‖ ∧ finrank ℝ P < 2*t^(splitSize t (finrank ℝ E)) ∧
      ‖Pᗮ.starProjection * (D-θ • 1)‖ ≤ (tower t 4)⁻¹ := by
  let p := blockStages (splitSize t (finrank ℝ E)) big a.dim a.index
  obtain ⟨x,hx,hard,_⟩ := a.cells.uniform
  have q : t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by have := pair_rank big a.rank; omega
  have f : (finrank ℝ E : ℝ)^2*(p.g⁻¹*(2*p.test h)) ≤
      (outer big).τ i-4*blockTrack t i h :=
    le_sub_iff_add_le.mpr (p.fit h a.stage _ le_rfl)
  have tiny : blockTrack t i h * tower t 1164960 ≤ 2*p.test h := by
    refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 1164960 ≤ 1165035))
      ((block_δ big i).le.trans (block_base big i h))).trans ?_
    exact le_mul_of_one_le_left (p.ep _ a.stage) (by norm_num)
  have g (y) (hy : y ∈ s) : ‖D*op ((U x)⁻¹*U y)-op ((U x)⁻¹*U y)*D‖ ≤ 2*p.test h :=
    (fixed _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)).trans tiny
  obtain ⟨θ,P,u,r,_,m⟩ := hard.median p.rp q symm g p.gp f
  exact ⟨θ,P,u,r,m.trans (p.gap _ le_rfl)⟩

omit [DecidableEq (Rot E)] in
theorem scale_close {d θ : ℝ} (dp : 0 ≤ d) (P : Submodule ℝ E)
    (tr : ⟪vec (1 : E →L[ℝ] E),vec (d • D)⟫ = finrank ℝ E)
    (flat : d*‖D‖ ≤ 10) (scalar : |θ| ≤ ‖D‖)
    (small : ‖Pᗮ.starProjection*(D-θ • 1)‖ ≤ (tower t 4)⁻¹) :
    ‖vec (1-d • D)‖^2 ≤ 800*finrank ℝ P + 2*finrank ℝ E*(d*(tower t 4)⁻¹)^2 := by
  apply normalized_close (a := d*θ) P tr
  · rw [← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg dp]
    have u : ‖θ • (1:E →L[ℝ] E)‖ ≤ ‖D‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (opNorm_le_bound _ zero_le_one
        fun x => by simp)).trans scalar
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) dp).trans ?_
    linarith only [flat,mul_le_mul_of_nonneg_left u dp]
  rw [← smul_smul,← smul_sub,mul_smul_comm,norm_smul,Real.norm_of_nonneg dp]
  exact mul_le_mul_of_nonneg_left small dp

end Sketch
end BGT.Gap.Power.Rotations
