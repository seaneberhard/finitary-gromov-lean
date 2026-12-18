/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpanPrice
public import PowerGap.GraphSpectrum

/-! Entrywise polynomial constraints lifted to moving orthonormal eigenbases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable {b : OrthonormalBasis A ℝ E}

def specOp (b : OrthonormalBasis A ℝ E) (z : A → ℝ) : E →L[ℝ] E :=
  ∑ i, z i • InnerProductSpace.rankOne ℝ (b i) (b i)

theorem specOp_apply (z : A → ℝ) (i : A) :
    specOp b z (b i) = z i • b i := by
  simp [specOp,_root_.sum_apply,smul_apply,rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal,ite_smul]

theorem specOp_ext {T : E →L[ℝ] E} {z : A → ℝ}
    (h : ∀ i, T (b i) = z i • b i) : specOp b z = T := by
  apply ContinuousLinearMap.coe_injective
  exact b.toBasis.ext fun i => (specOp_apply z i).trans (h i).symm

theorem specOp_mul (z w : A → ℝ) :
    specOp b (z*w) = specOp b z * specOp b w := by
  apply specOp_ext
  intro i
  change specOp b z (specOp b w (b i)) = _
  rw [specOp_apply,map_smul,specOp_apply,smul_smul,mul_comm]
  rfl

theorem specOp_one : specOp b 1 = 1 := by
  apply specOp_ext
  intro i
  simp

def liftRows (b : I → OrthonormalBasis A ℝ E) (W : Submodule ℝ (I → ℝ)) :
    Submodule ℝ (I → A → ℝ) where
  carrier := {z | ∀ x y : E, (fun i => ⟪specOp (b i) (z i) x,y⟫) ∈ W}
  add_mem' := by
    intro z w hz hw x y
    have e (i : I) : specOp (b i) ((z+w) i) = specOp (b i) (z i)+specOp (b i) (w i) := by
      apply specOp_ext
      intro j
      simp only [add_apply,specOp_apply,← add_smul,Pi.add_apply]
    simp_rw [e,add_apply,inner_add_left]
    exact W.add_mem (hz x y) (hw x y)
  zero_mem' := by
    intro x y
    simp [specOp]
    exact W.zero_mem
  smul_mem' := by
    intro r z hz x y
    have e (i : I) : specOp (b i) ((r • z) i) = r • specOp (b i) (z i) := by
      apply specOp_ext
      intro j
      simp only [smul_apply,specOp_apply,smul_smul,Pi.smul_apply,smul_eq_mul]
    simp_rw [e,smul_apply,real_inner_smul_left]
    exact W.smul_mem r (hz x y)

end Sketch
end BGT.Gap.Power.Rotations
