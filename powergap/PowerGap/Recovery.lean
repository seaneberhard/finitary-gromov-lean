/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualMotion

/-! Record a subspace of inputs and control all adjoint outputs off the remaining subspace. Extra recorded directions are allowed at every stage. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

open ContinuousLinearMap
variable {H : Submodule ℝ F}

variable {U₀ W₀ : Submodule ℝ F} {Y : Finset (Rot F)} {j : ℕ}

def Recovers (t : ℕ) (Y : Finset (Rot F)) (H U₀ : Submodule ℝ F) (j : ℕ) : Prop :=
  ∀ W : Submodule ℝ F, U₀ ≤ W → ∀ V ∈ Y,
    ‖(op V-1)*W.starProjection‖ ≤ invPower t 2000000 →
    ∀ z : F, ‖z‖ = 1 →
      ‖Hᗮ.starProjection (Wᗮ.starProjection (adjoint (op V-1) z))‖ ≤ invPower t j

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem recover_zero (big : 6000001 ≤ t) (T : Submodule ℝ F) (Y : Finset (Rot F)) (j : ℕ) :
    Recovers t Y Tᗮ T j := by
  intro W w V _ _ z _
  have h := orthogonal_le w (Wᗮ.starProjection_apply_mem (adjoint (op V-1) z))
  rw [starProjection_orthogonal_val,starProjection_eq_self_iff.mpr h,sub_self,norm_zero]
  exact (invPower_pos big _).le

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem Recovers.final (big : 6000001 ≤ t) (r : Recovers t Y H U₀ 120000)
    (u : V ∈ Y) (q : ‖(op V-1)*(U₀ ⊔ H : Submodule ℝ F).starProjection‖ ≤ (tower t 4)⁻¹) :
    ‖op V-1‖ ≤ 1/10000 := by
  let W := U₀ ⊔ H
  have l := q.trans (fine_mesh big)
  rw [← adjoint.norm_map (op V-1)]
  refine opNorm_le_of_unit_norm (by norm_num) fun z a => ?_
  have p := (recorded_adjoint l a).trans (invPower_tiny big (by decide))
  have g := r W le_sup_left _ u l z a
  have v : Wᗮ.starProjection (adjoint (op V-1) z) ∈ Hᗮ :=
    orthogonal_le (show H ≤ W from le_sup_right) (Wᗮ.starProjection_apply_mem _)
  rw [starProjection_eq_self_iff.mpr v] at g
  nth_rw 1 [← starProjection_add_starProjection_orthogonal (K := W) (adjoint (op V-1) z)]
  exact (norm_add_le _ _).trans
    ((add_le_add p (g.trans (invPower_tiny big (by decide)))).trans (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
