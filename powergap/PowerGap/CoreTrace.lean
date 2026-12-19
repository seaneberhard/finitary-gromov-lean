/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreNear
public import PowerGap.TraceFit
public import PowerGap.ProbeFourth

/-! The Hilbert–Schmidt cost on and off a small exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


theorem NearOn.energy (a : NearOn V 1 r η) (nn : 0 ≤ η) :
    ‖vec (op V-1)‖^2 ≤ 8*r + 2*finrank ℝ E*η^2 := by
  obtain ⟨P,g,p⟩ := a
  have h : ‖(op V-1)*Pᗮ.starProjection‖ ≤ η := by
    apply opNorm_le_bound _ nn
    intro x
    refine (p _ (Pᗮ.starProjection_apply_mem x)).trans ?_
    exact mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) nn
  have t : ‖Pᗮ.starProjection * adjoint (op V-1)‖ ≤ η := by
    rwa [← adjoint.norm_map,transpose_mul,proj_adj,adjoint_adjoint]
  have g' : (finrank ℝ P:ℝ) ≤ r := by exact_mod_cast g
  have i : ‖op V-1‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (by simpa only [map_one] using norm_op (1 : Rot E))).trans_eq
      (by norm_num))
  rw [← vec_adjoint]
  apply (project_sq P _).trans
  apply add_le_add
  · rw [adjoint.norm_map]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left g' (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) i 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t 2) (by positivity)

variable [Nontrivial E]

theorem NearOn.arc (s : ScalarList J K) (p : EarlyOrbit D J H 1 V) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (hi : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  have f := b.flat s nn tiny (by omega) (p.initial (by decide)) hi
  obtain ⟨u,X,h⟩ := flat_mean s p.central f ph nn tiny
  obtain ⟨P,g,v⟩ := flat_singular s h few pos room
  refine ⟨u,h.unit,P,g,?_⟩
  intro x hx
  have w := ((op V-scaleMatrix J u)*Pᗮ.starProjection).le_opNorm x
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx] at w
  exact w.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
