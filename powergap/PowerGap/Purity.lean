/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Raw

/-! The purity sum indexed by a single coordinate is exactly the Hilbert–Schmidt square of the corresponding two-slot reduction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {A B X E F : Type} [Fintype A] [Fintype B] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def reframe (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E) (v : X → E) (y : B) :=
  pack b (fun a => v (e.symm (a,y)))

omit [Fintype X] [Fintype B] in
theorem reframe_mass (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) (y : B) :
    ‖reframe e b v y‖^2 = ∑ a, ‖v (e.symm (a,y))‖^2 := pack_norm _ _

theorem reframe_total (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) :
    ∑ y, ‖reframe e b v y‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [reframe_mass]
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),Fintype.sum_prod_type,sum_comm]

theorem swap_sums (f : A → A → B → B → ℝ) :
    ∑ a, ∑ c, ∑ y, ∑ z, f a c y z = ∑ y, ∑ z, ∑ a, ∑ c, f a c y z := by
  let g := fun p : A × A => fun q : B × B => f p.1 p.2 q.1 q.2
  simpa only [g,Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := g))

omit [Fintype X] in
theorem purity_eq (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) : purity e v = ‖raw (reframe e b v)‖^2 := by
  rw [purity,Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,part,raw,sum_inner,inner_sum,pairs,join,
    inner_tmul,reframe,pack_inner,sum_mul_sum]
  exact swap_sums (fun a c z y =>
    ⟪v (e.symm (a,y)),v (e.symm (a,z))⟫ * ⟪v (e.symm (c,y)),v (e.symm (c,z))⟫)

end Sketch
end BGT.Gap.Power.Rotations
