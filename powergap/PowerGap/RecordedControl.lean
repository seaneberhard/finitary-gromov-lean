/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdjointSample

/-! Reconstruct a rotation in operator norm from its action on the sample range and on the exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct Submodule ContinuousLinearMap
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {t k : ℕ} {big : 6000001 ≤ t} {T Q W : Submodule ℝ F} {N M : F ⊗[ℝ] F}
  {ε : ℝ} {f : F → F} {V U : Rot F} {x y z g : F}

variable {Y : Finset (Rot F)} {D : F →L[ℝ] F}

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (b : OrthonormalBasis I ℝ X)
  {P : F ⊗[ℝ] X}

theorem unrecorded_norm (big : 6000001 ≤ t) {r : ℝ}
    (b : invPower t 300005*r^2 ≤ (invPower t 789997)^2) : r ≤ 1/6000001 := by
  refine (le_of_sq_le_sq ?_ (invPower_pos big 1).le).trans (invPower_tiny big (by decide))
  apply le_of_mul_le_mul_left _ (invPower_pos big 300005)
  refine b.trans ?_
  rw [invPower_pow,invPower_pow,invPower_mul]
  exact invPower_mono big (by decide)

theorem recorded_control (big : 6000001 ≤ t)
    (r : ‖D*W.starProjection‖ ≤ invPower t 2000000)
    (l : ∀ z ∈ Wᗮ, invPower t 300005*‖z‖^2 ≤ ⟪N,dyad z⟫)
    (m : ∀ z : F, ‖z‖ = 1 →
      ⟪N,dyad (Wᗮ.starProjection (adjoint D z))⟫ ≤ (invPower t 789997)^2) :
    ‖D‖ ≤ 1/10000 := by
  rw [← adjoint.norm_map D]
  refine opNorm_le_of_unit_norm (by norm_num) fun z a => ?_
  have j := unrecorded_norm big ((l _ (Wᗮ.starProjection_apply_mem _)).trans (m z a))
  have p := (recorded_adjoint r a).trans (invPower_tiny big (by decide))
  nth_rw 1 [← starProjection_add_starProjection_orthogonal (K := W) (adjoint D z)]
  exact (norm_add_le _ _).trans ((add_le_add p j).trans (by norm_num))

theorem SmoothField.control (h : SmoothField big k Y f) (v : k*t^280668 < t^300000)
    (p : ‖P‖ ≤ power t 300000) (q : LinearMap.range (mat P).toLinearMap ≤ W)
    (l : ∀ z ∈ Wᗮ, invPower t 300005*‖z‖^2 ≤ ⟪signedSample b (outerField f) P,dyad z⟫)
    (u : V ∈ Y) (r : ‖(op V-1)*W.starProjection‖ ≤ (tower t 4)⁻¹) :
    ‖op V-1‖ ≤ 1/10000 :=
  recorded_control big (r.trans (fine_mesh big)) l
    (fun _ a => h.record_test b v p q u (r.trans (fine_mesh big)) a)

end Sketch
end BGT.Gap.Power.Rotations
