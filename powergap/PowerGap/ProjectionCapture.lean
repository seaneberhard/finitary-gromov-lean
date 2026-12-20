/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CaptureCost

/-! Simultaneous control in an adjusted block, with all tests using the original relative letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

theorem Captures.unit (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (hx : x ∈ Qᗮ) :
    ‖P.starProjection x‖ ≤ δ*‖x‖ := by
  by_cases eq : x = 0
  · simp [eq]
  have n := norm_pos_iff.mpr eq
  have e := a P rank f (‖x‖⁻¹ • x) (Qᗮ.smul_mem _ hx)
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg n.le,inv_mul_cancel₀ n.ne'])
  rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg n.le,inv_mul_le_iff₀ n,mul_comm] at e
  exact e

theorem Captures.dual (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (hx : x ∈ P) (dp : 0 ≤ δ) :
    ‖Qᗮ.starProjection x‖ ≤ δ*‖x‖ := by
  let y := Qᗮ.starProjection x
  by_cases e : y = 0
  · change ‖y‖ ≤ _
    rw [e,norm_zero]
    exact mul_nonneg dp (norm_nonneg _)
  have v := a.unit rank f (show y ∈ Qᗮ from (Qᗮ.orthogonalProjectionOnto x).prop)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr e)
  calc
    ‖y‖ * ‖y‖ = ⟪P.starProjection y,x⟫ := by
      rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,← sq]
      exact (proj_inner Qᗮ x).symm
    _ ≤ ‖P.starProjection y‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)

set_option exponentiation.threshold 25000000
variable {t i h : ℕ} {big : 6000001 ≤ t} [Finite I] [DecidableEq (Rot E)]
  {J K : E →L[ℝ] E}

theorem rigid_rel (a : Ready big i h s U J K) :
    Rigid (relatives s U) (fun V => op V) (t^(splitSize t (finrank ℝ E)))
      ((outer big).τ i-4*blockTrack t i h) := by
  obtain ⟨b,hb,rig,_⟩ := a.cells.uniform
  intro P p
  exact rig P fun x hx => p _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩)

theorem common (a : Ready big i h s U J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s U) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 1164960)
        (tower t 1164840)⁻¹ Q := by
  apply CaptureBudget.common (m := 2^(t^1164850)) (g := (tower t 1164860)⁻¹)
    (τ := (outer big).τ i-4*blockTrack t i h)
  have p := (block_δ big i).le.trans (block_base big i h)
  refine ⟨rigid_rel a,capture_dim big a.rank,mul_nonneg p (tower_pos _ _).le,
    inv_pos.mpr (tower_pos _ _),?_,inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
  all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
  · exact capture_cost big a.dim a.stage
  · exact capture_small big a.dim
  · exact capture_large big a.dim

end Sketch
end BGT.Gap.Power.Rotations
