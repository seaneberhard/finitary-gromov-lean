/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermScalar
public import PowerGap.PlanePolar
public import PowerGap.ScalarPhase

/-! Near-identity words commute on the restricted action up to the error of the lifts. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

theorem TerminalScalar.main_ce (p : TerminalScalar D J P ε ρ)
    (a : U ∈ D) (b : V ∈ D) (small : ud U 1 ≤ ρ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (c : Shadows P.subtypeₗᵢ U L σ) (d : Shadows P.subtypeₗᵢ V N σ) :
    ce L N ≤ 6*σ+2*ε := by
  obtain ⟨u,y⟩ := p.phase _ a small
  obtain ⟨K,s⟩ := p.scalar
  obtain ⟨v,h⟩ := p.base
  let A := scaleMatrix J u
  have t := ((op U-op (1:Rot E)).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [Submodule.norm_coe,h,mul_one] at t
  have r := slice_on_one (U:=U) s y h t
  have m : ‖A‖ ≤ 3 := by
    have w : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
    exact (norm_le_norm_sub_add A 1).trans ((add_le_add r w).trans (by linarith))
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have a₁ : ‖(L (N z) : E)-A (N z:E)‖ ≤ (σ+ε)*‖z‖ := by
    have l := c (N z)
    have j := y (N z)
    rw [N.norm_map] at l j
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U (N z:E)) _).trans
      (add_le_add ((norm_sub_rev _ _).le.trans l) j)
  have a₂ : ‖A (N z:E)-V (U (z:E))‖ ≤ (3*σ+ε)*‖z‖ := by
    have j : A (V (z:E)) = V (A (z:E)) :=
      congrArg (fun H : E →L[ℝ] E => H (z:E)) (scale_central (p.central _ b) u).eq
    rw [add_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A (V (z:E))) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,← map_sub]
      exact (A.le_opNorm _).trans (mul_le_mul m (d z) (norm_nonneg _) (by norm_num))
    rw [j,← map_sub,V.norm_map,norm_sub_rev]
    exact y z
  have a₃ := d.mul c z
  change ‖L (N z)-N (L z)‖ ≤ _
  rw [← P.subtypeₗᵢ.norm_map (_-_),map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V (U (z:E))) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (A (N z:E)) _).trans
      (add_le_add a₁ a₂)) a₃).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
