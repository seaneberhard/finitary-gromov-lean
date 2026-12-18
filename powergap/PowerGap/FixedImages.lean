/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedUnit

/-! A low-dimensional almost-isometric image is obtained for all the chosen vectors simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

variable [FiniteDimensional ℝ F]
  {I : Type} {S : Finset I} {v : I → F} {X : F →L[ℝ] F} {P : Submodule ℝ F}

theorem fixed_images (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (unit : ∀ i ∈ S, ‖v i‖ = 1) (tiny : 2*ε < 1)
    (moved : ∀ i ∈ S, ‖X (v i) - v i‖ ≤ ε) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ finrank ℝ P ∧
      ∃ f : I → Q, (∀ i ∈ S, ‖f i‖ = 1) ∧
        ∀ i ∈ S, ∀ j ∈ S, |⟪f i,f j⟫| ≤ |⟪v i,v j⟫|+8*ε := by
  classical
  obtain ⟨Q,r,h⟩ := fixed_space cut
  have a (i : I) (hi : i ∈ S) : ∃ z : Q, ‖z‖ = 1 ∧ ‖v i-(z:F)‖ ≤ 2*(2*ε) := by
    obtain ⟨y,hy,close⟩ := h (v i)
    exact unit_in_space (unit i hi)
      (close.trans (mul_le_mul_of_nonneg_left (moved i hi) (by norm_num))) tiny hy
  choose! f b c using a
  refine ⟨Q,r,f,b,?_⟩
  intro i hi j hj
  change |⟪(f i:F),(f j:F)⟫| ≤ _
  exact (inner_nearby (unit i hi) (show ‖(f j:F)‖ = 1 from b j hj) (c i hi) (c j hj)).trans_eq
    (by ring)

end Sketch
end BGT.Gap.Power.Rotations
