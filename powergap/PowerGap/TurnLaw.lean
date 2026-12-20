/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnTolerance

/-! A common distribution of conjugators, at the precision needed for the exceptional projection alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

set_option exponentiation.threshold 25000000

variable {L : Type} [Finite L] [DecidableEq (Rot E)] {t i h q : ℕ} {big : 6000001 ≤ t}
  {s r : Finset L} {U : L → Rot E} {J K D : E →L[ℝ] E}
theorem coarse_scalar_cut (a : Ready big i h s U J K)
    (symm : D.toLinearMap.IsSymmetric)
    (fixed : Fixed (relatives s U) id D (blockTrack t i h*tower t 1165035)) :
    ∃ (θ : ℝ) (P : Submodule ℝ E), |θ| ≤ ‖D‖ ∧ finrank ℝ P < 2*t^(splitSize t (finrank ℝ E)) ∧
      ‖Pᗮ.starProjection * (D-θ • 1)‖ ≤ (tower t 4)⁻¹ := by
  let p := blockStages (splitSize t (finrank ℝ E)) big a.dim a.index
  obtain ⟨x,hx,hard,_⟩ := a.cells.uniform
  have q : t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by have := pair_rank big a.rank; omega
  have f : (finrank ℝ E : ℝ)^2*(p.g⁻¹*(2*p.test h)) ≤
      (outer big).τ i-4*blockTrack t i h :=
    le_sub_iff_add_le.mpr (p.fit h a.stage _ le_rfl)
  have tiny : blockTrack t i h * tower t 1165035 ≤ 2*p.test h := by
    refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 1165035 ≤ 1165035))
      ((block_δ big i).le.trans (block_base big i h))).trans ?_
    exact le_mul_of_one_le_left (p.ep _ a.stage) (by norm_num)
  have g (y) (hy : y ∈ s) : ‖D*op ((U x)⁻¹*U y)-op ((U x)⁻¹*U y)*D‖ ≤ 2*p.test h :=
    (fixed _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)).trans tiny
  obtain ⟨θ,P,u,r,_,m⟩ := hard.median p.rp q symm g p.gp f
  exact ⟨θ,P,u,r,m.trans (p.gap _ le_rfl)⟩

theorem turn_law (a : Ready big i h s U J K) :
    ∃ (law : Law E) (q : ℕ), law.Short (relatives s U) q ∧
      (2*(q:ℝ)+1)*(blockTrack t i h*tower t 1164975) ≤ (tower t 1164750)⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed (relatives s U) id (law.mean (tilted P))
        (blockTrack t i h*tower t 1165035) := by
  have p := turn_positive big i h
  let e := blockTrack t i h*tower t 1165010
  have ep : 0 < e := mul_pos p (tower_pos _ _)
  have sm : e ≤ 1 := (turn_tiny big a.index a.stage).trans (inv_le_one_of_one_le₀ (tower_one _ _))
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,short,test⟩ := short_law (a := 0) (l := t^1899963)
    (relatives s U) ep p (turn_box big i h) lo le_rfl
  rw [pow_zero,inv_one,mul_one] at test
  refine ⟨law,_,short,turn_short_move big a.index a.stage (turn_length big a.dim i h hi).1,?_⟩
  intro P V hv
  refine (tilted_fix P test p.le ep.le V hv).trans ?_
  have z : blockTrack t i h ≤ e := le_mul_of_one_le_right p.le (tower_one _ _)
  have u : 8*e ≤ blockTrack t i h*tower t 1165035 := by
    unfold e
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ p.le
    have r := (by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 1165010 (by decide))
    exact (mul_le_mul_of_nonneg_right r (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  linarith only [z,u,mul_le_of_le_one_right p.le sm]

end Sketch
end BGT.Gap.Power.Rotations
