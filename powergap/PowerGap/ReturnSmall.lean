/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProtectedSpread
public import PowerGap.Spread

/-! The part remaining after the spectral cut must contract by a fixed factor. -/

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

def InPlace (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (s : Finset A) (U : A → Rot E) (T : E ⊗[ℝ] F) (ε : ℝ) :=
  ∀ V ∈ relatives s U, ‖T - rotateFirst b c V T‖ ≤ ε

def BlockStable (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (s : Finset A) (U : A → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) :=
  ∀ V ∈ relatives s U, ∀ X, L.starProjection (rotateFirst b c V X) =
    rotateFirst b c V (L.starProjection X)

omit [Finite A] in
theorem BlockStable.project (a : BlockStable b c s U L) (f : InPlace b c s U T ε) :
    InPlace b c s U (L.starProjection T) ε := by
  intro V hV
  rw [← a V hV,← map_sub]
  exact (L.norm_starProjection_apply_le _).trans (f V hV)

omit [Finite A] in
theorem BlockStable.orth (a : BlockStable b c s U L) : BlockStable b c s U Lᗮ := by
  intro V hV X
  simp only [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub,a V hV]

omit [DecidableEq (Rot E)] in
theorem renorm_flat (high : 3/5 < ‖T‖) (flat : √(finrank ℝ E:ℝ)*‖mat T‖ ≤ 8/5) :
    (finrank ℝ E:ℝ)*‖marginal (‖T‖⁻¹ • T)‖ ≤ 10 := by
  have p : 0 < ‖T‖ := by linarith
  rw [marginal_norm,map_smul,norm_smul,norm_inv,Real.norm_of_nonneg p.le,mul_pow,inv_pow,
    mul_comm _ (‖mat T‖^2),← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have q := pow_le_pow_left₀ (by positivity) flat 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at q
  nlinarith

theorem return_small (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (cost : 4*ε ≤ blockTrack t i h*tower t 1164960) :
    ‖W‖ ≤ 2/3 := by
  obtain ⟨small,low⟩ := spread.return_flat rank (power_one big _)
    hz norm hw flat
  let X := Lᗮ.starProjection W
  have fn : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have goal : ‖X‖ ≤ 3/5 := by
    by_contra! high
    have p : 0 < ‖X‖ := by linarith
    have harm := kill _ (Lᗮ.smul_mem (‖X‖⁻¹) (show X ∈ Lᗮ from (Lᗮ.orthogonalProjectionOnto W).prop))
    obtain ⟨V,hV,bad⟩ := no_flat b c a ord
      (by rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne'])
      (renorm_flat high low) harm
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg p.le,
      mul_left_comm,lt_inv_mul_iff₀ p] at bad
    have k := fn V hV
    have n := ((norm_nonneg _).trans k)
    nlinarith only [k,n,bad,high,cost]
  have eq : X = W-L.starProjection W := by unfold X; rw [L.starProjection_orthogonal]; rfl
  rw [eq] at goal
  linarith only [goal,small,norm_le_norm_sub_add W (L.starProjection W)]

end Sketch
end BGT.Gap.Power.Rotations
