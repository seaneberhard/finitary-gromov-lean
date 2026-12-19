/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMatrix
public import PowerGap.EvaluationWeights
public import Mathlib.Algebra.Algebra.Operations

/-! Bracket entries are products of four matrix coordinates. We only pay for the span of the tests, even when their parameters are chosen after both draws. -/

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

variable {I : Type} {R S : I → Rot E} {W T : Submodule ℝ (I → ℝ)}

theorem back_entry_row (m : ∀ x y : E, (fun i => ⟪op (R i) x,y⟫) ∈ W)
    (A : E →L[ℝ] E) (x z : E) : (fun i => ⟪back (R i) A x,z⟫) ∈ W * W := by
  let e := stdOrthonormalBasis ℝ E
  have eq : (fun i => ⟪back (R i) A x,z⟫) =
      ∑ j, (fun i => ⟪op (R i) x,adjoint A (e j)⟫) * (fun i => ⟪op (R i) z,e j⟫) := by
    ext i
    simp only [back,mul_apply_eq_comp,adjoint_inner_left,Finset.sum_apply,
      Pi.mul_apply,adjoint_inner_right A]
    rw [← e.sum_inner_mul_inner]
    exact sum_congr rfl fun j _ => by rw [real_inner_comm (e j) (op (R i) z)]
  rw [eq]
  exact (W * W).sum_mem fun _ _ => Submodule.mul_mem_mul (m _ _) (m _ _)

theorem back_pair_row (m : ∀ x y : E, (fun i => ⟪op (R i) x,y⟫) ∈ W)
    (n : ∀ x y : E, (fun i => ⟪op (S i) x,y⟫) ∈ T)
    (A B : E →L[ℝ] E) (x z : E) :
    (fun i => ⟪(back (R i) A * back (S i) B) x,z⟫) ∈ W * W * (T * T) := by
  let e := stdOrthonormalBasis ℝ E
  have eq : (fun i => ⟪(back (R i) A * back (S i) B) x,z⟫) =
      ∑ j, (fun i => ⟪back (R i) A (e j),z⟫) * (fun i => ⟪back (S i) B x,e j⟫) := by
    ext i
    rw [mul_apply_eq_comp,← adjoint_inner_right,← e.sum_inner_mul_inner,Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.mul_apply,adjoint_inner_right,mul_comm]
  rw [eq]
  exact (W * W * (T * T)).sum_mem fun _ _ =>
    Submodule.mul_mem_mul (back_entry_row m _ _ _) (back_entry_row n _ _ _)

theorem bracket_row (m : ∀ x y : E, (fun i => ⟪op (R i) x,y⟫) ∈ W)
    (n : ∀ x y : E, (fun i => ⟪op (S i) x,y⟫) ∈ T)
    (A B : E →L[ℝ] E) (x z : E) :
    (fun i => bracketEntry A B x z (R i) (S i)) ∈ W * W * (T * T) := by
  have k := back_pair_row n m B A x z
  rw [mul_comm (T * T)] at k
  simp only [bracketEntry,lieDelta,sub_apply,inner_sub_left]
  exact (W * W * (T * T)).sub_mem (back_pair_row m n _ _ _ _) k

theorem restricted_bracket_bound (μ : Law E) (W T : Submodule ℝ (Rot E × Rot E → ℝ))
    (m : ∀ x y : E, (fun i : Rot E × Rot E => ⟪op i.1 x,y⟫) ∈ W)
    (n : ∀ x y : E, (fun i : Rot E × Rot E => ⟪op i.2 x,y⟫) ∈ T)
    [FiniteDimensional ℝ ↥(W * W * (T * T))]
    (g : Rot E → Rot E → ℝ) {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ∃ A B : E →L[ℝ] E, ∃ x z : E,
      g r.2 s.2 ≤ (bracketEntry A B x z r.2 s.2)^2 ∧
      twoDraw μ (fun R S => (bracketEntry A B x z R S)^2) ≤ c) :
    twoDraw μ g ≤ (finrank ℝ ↥(W * W * (T * T)) : ℝ)*c := by
  let D := W * W * (T * T)
  let L (U V : Rot E) : D →ₗ[ℝ] ℝ := (LinearMap.proj (U,V)).comp D.subtype
  refine two_draw_eval μ L g pos ?_
  intro r hr s hs
  obtain ⟨A,B,x,z,p,q⟩ := h r hr s hs
  exact ⟨⟨_,bracket_row (R := Prod.fst) (S := Prod.snd) m n A B x z⟩,p,q⟩

end Sketch
end BGT.Gap.Power.Rotations
