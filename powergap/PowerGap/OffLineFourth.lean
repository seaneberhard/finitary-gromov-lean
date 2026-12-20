/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedWitness
public import PowerGap.EntryBudget
public import PowerGap.PulseCommutator

/-! Fourth moment obstruction to uniformly small paired entries of the commutator. -/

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

variable {h q : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t : ℕ}

theorem offLine_norm (J K M : E →L[ℝ] E) (n : ‖x‖ = 1) :
    ‖offLine J K M x‖ ≤ ‖M‖ :=
  ((fieldLine J K x)ᗮ.norm_starProjection_apply_le _).trans
    ((M.le_opNorm _).trans_eq (by rw [n,mul_one]))

theorem offLine_bounds (J K : E →L[ℝ] E) (n : ‖x‖ = 1) (a : ‖offset Y‖ ≤ h) :
    ‖offLine J K (offset Y) x‖ ≤ h ∧
    ‖offLine J K (offset Y) x + offLine J K (adjoint (offset Y)) x‖ ≤ h^2 := by
  refine ⟨(offLine_norm _ _ _ n).trans a,?_⟩
  unfold offLine
  rw [← map_add,← add_apply]
  exact (offLine_norm _ _ _ n).trans ((offset_adj_error Y).trans
    (pow_le_pow_left₀ (norm_nonneg _) a 2))

theorem offLine_fourth (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (a : ‖offset Y‖ ≤ h) (b : h ≤ 1) (g : h^3 ≤ q)
    (l : MomentLaw μ t Q J K) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E)
    (e : 8*(dR E)^6*(tower t 1164810)⁻¹ ≤ h^6)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q) :
    ‖offLine J K (offset Y) x‖^4 ≤ (finrank ℝ E : ℝ)*
        (52*((finrank ℝ E:ℝ)^2+1)^4 + 2)*q^2 := by
  have hp := (norm_nonneg _).trans a
  have v := pow_le_pow_left₀ (show 0 ≤ h^3 by positivity) g 2
  rw [← pow_mul] at v
  change h^6 ≤ q^2 at v
  have w := pow_le_pow_left₀ (show 0 ≤ q+4*h^3 by
    have qp := (show 0 ≤ h^3 by positivity).trans g
    positivity) (show q+4*h^3 ≤ 5*q by linarith only [g]) 2
  let a₀ := offLine J K (offset Y) x
  let c₀ := offLine J K (adjoint (offset Y)) x
  let F (R S : Rot E) := ⟪R.symm a₀,S.symm c₀⟫^2
  have p : twoDraw μ F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(26*q^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr u hu
    obtain ⟨x₀,z₀,U,V,i,j,k,y⟩ := mixed_witness s f n (offset Y) r.2 u.2 d
    refine ⟨_,_,_,_,y,(shift_bracket l j k o (a.trans b) i.left.le i.right.le).trans ?_⟩
    have z := pulse_estimate a m i
    linarith only [z,w,e,v]
  obtain ⟨i,j⟩ := offLine_bounds J K n a
  refine (gram_cross μ i j).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 2*twoDraw μ F + 2*h^6 ≤ _
  linarith only [p,v]

end Sketch
end BGT.Gap.Power.Rotations
