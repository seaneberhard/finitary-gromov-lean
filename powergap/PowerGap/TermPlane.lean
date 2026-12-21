/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlicePlaneCut
public import PowerGap.TermScalar
public import PowerGap.RotationJet
public import PowerGap.ProbeBudget

/-! Use the scalar description of short words on the chosen plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}



variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [DecidableEq (Rot E)]

def termSmall (D : Finset (Rot E)) (u : ℕ) := D.filter (fun Y => ud Y 1 ≤ invPower u 72000000)

omit [FiniteDimensional ℝ E] in
theorem termSmall_fit (big : 6000001 ≤ u) (Y : Rot E) (y : Y ∈ termSmall D u) :
    ‖offset Y‖*(power u 18000000)^4 ≤ 1 := by
  have h := (mem_filter.mp y).2
  rw [ud,map_one] at h
  rw [power_pow]
  refine (mul_le_mul_of_nonneg_right h (power_pos big _).le).trans ?_
  exact (inv_mul_cancel₀ (power_pos big 72000000).ne').le

theorem ScalarPlane.terminal
    (pl : ScalarPlane D (termSmall D u) J P r ε)
    (s : ScalarList J K) (central : ∀ Y ∈ D, J*op Y = op Y*J)
    (low : finrank ℝ Pᗮ < finrank ℝ E) :
    TerminalScalar D J P ε (invPower u 72000000) := by
  obtain ⟨x,b,a⟩ := perp_unit low
  rw [orthogonal_orthogonal] at b
  refine ⟨⟨K,s⟩,⟨⟨x,b⟩,a⟩,central,?_⟩
  intro U h v
  obtain ⟨z,m⟩ := pl.active U (mem_filter.mpr ⟨h,v⟩)
  refine ⟨z,fun w => ?_⟩
  have j := (((op U-scaleMatrix J z)*P.starProjection).le_opNorm (w:E)).trans
    (mul_le_mul_of_nonneg_right m (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr w.property] at j
  exact j

end Sketch
end BGT.Gap.Power.Rotations
