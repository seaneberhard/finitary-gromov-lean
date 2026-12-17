/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarAverage

/-! Only the infinitesimal direction has to commute with the scalar list. A different skew matrix can be used in the test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

def tiltGen (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :=
  (1/4:ℝ) • ∑ i, adjoint (P*R i) * H * (P*R i)

theorem tiltGen_eq (R : Fin 4 → E →L[ℝ] E) (P H : E →L[ℝ] E) :
    tiltGen R P H = (1/4:ℝ) • fourConj R (adjoint P * H * P) := by
  simp only [tiltGen,fourConj,transpose_mul,mul_assoc]

theorem tiltGen_skew (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) (a : adjoint H = -H) :
    adjoint (tiltGen R P H) = -tiltGen R P H := by
  simp only [tiltGen,map_smulₛₗ,map_sum,transpose_mul,a,adjoint_adjoint,mul_neg,neg_mul,
    mul_assoc,sum_neg_distrib,smul_neg]
  simp

theorem tiltGen_small (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : ‖H‖ ≤ 1) :
    ‖tiltGen R P H‖ ≤ 1 := by
  have z i := mul_small p (r i)
  have a i := mul_small (mul_small ((adjoint.norm_map _).le.trans (z i)) h) (z i)
  rw [tiltGen,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => a i)) (norm_nonneg _)).trans ?_
  norm_num

theorem tiltGen_thin (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (h : Thin H η) :
    Thin (tiltGen R P H) η := by
  have z i := mul_small p (r i)
  have a i := (h.left ((adjoint.norm_map _).le.trans (z i))).right (z i)
  have v := (Thin.sum univ _ (fun i _ => a i)).scale (1/4)
  rw [show |(1/4:ℝ)| * ((↑(univ : Finset (Fin 4)).card:ℝ)*η) = η by norm_num; ring] at v
  exact v

theorem Shield.tangent (p : Shield Q (units4 J K) P ε) (h : ScalarList J K)
    (a : adjoint H = -H) (c : ‖H‖ ≤ 1) :
    Tangent Q J K (tiltGen (units4 J K) P H) := by
  have d := units4_comm h (adjoint P*H*P)
  refine ⟨tiltGen_skew _ _ a,tiltGen_small (units4_bound h) p.bound c,?_,?_,?_⟩
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.1]
  · rw [tiltGen_eq,mul_smul_comm,smul_mul_assoc,d.2]
  intro x hx
  have u i : (P*units4 J K i) x = 0 := p.zero x hx i
  rw [tiltGen,smul_apply,sum_apply]
  refine Eq.trans (congrArg (fun z : E => (1/4:ℝ) • z) (sum_eq_zero ?_)) (smul_zero _)
  intro i _
  change (adjoint (P * units4 J K i) * H) ((P*units4 J K i) x) = 0
  rw [u,map_zero]

end Sketch
end BGT.Gap.Power.Rotations
