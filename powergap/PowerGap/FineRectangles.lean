/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatFactors

/-! The cost of two rectangular factors at a prescribed fine scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

theorem fine_rectangles (S : Finset I) (A : I → F →L[ℝ] E)
    (small : ∀ i ∈ S, ‖A i‖ ≤ 2) (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4)) :
    cost S A η ≤ 2^(l*(finrank ℝ F * finrank ℝ E)) := by
  have a := volume_cost S A (by positivity : 0 < η/4) (by linarith : (η/4+η/4)+(η/4+η/4) ≤ η)
    fits small
  rwa [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] E) ≃ₗ[ℝ] F →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap] at a

theorem fine_products (S : Finset I) (Y : I → E →L[ℝ] E)
    (A : I → F →L[ℝ] E) (B : I → E →L[ℝ] F)
    (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4))
    (h : ∀ i ∈ S, ‖A i‖ ≤ 2 ∧ ‖B i‖ ≤ 1 ∧ ‖Y i-(A i).comp (B i)‖ ≤ η) :
    cost S Y (5*η) ≤ 2^(2*l*(finrank ℝ F*finrank ℝ E)) := by
  have a := fine_rectangles S A (fun i hi => (h i hi).1) pos fits
  have b := fine_rectangles S B (fun i hi => (h i hi).2.1.trans (by norm_num)) pos fits
  refine (joint_cost S Y A B (σ := η) ?_).trans ((Nat.mul_le_mul a b).trans_eq ?_)
  swap
  · rw [Nat.mul_comm (finrank ℝ E),← pow_add]; congr 1; ring
  intro i hi j hj u v
  have k := rectangle_distance (h i hi).1 (h j hj).2.1 v u
  exact (dist_through _ _ _ _).trans ((add_le_add (add_le_add
    (h i hi).2.2 k) (h j hj).2.2).trans_eq (by ring))

theorem fine_scalars (S : Finset I) (z : I → ℂ) (small : ∀ i ∈ S, ‖z i‖ = 1)
    (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4)) :
    cost S z (5*η) ≤ 2^(l*2) := by
  have a := volume_cost S z (by positivity : 0 < η/4)
    (by linarith : (η/4+η/4)+(η/4+η/4) ≤ 5*η) fits
    (fun i hi => (small i hi).le.trans (by norm_num))
  rwa [Complex.finrank_real_complex] at a

end Sketch
end BGT.Gap.Power.Rotations
