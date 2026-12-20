/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AverageMotion

/-! A packing estimate for approximate fixed points of a contraction with a controlled large singular subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

theorem detected_size (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2) (z : E) :
    ‖X z‖ ≤ ‖P.starProjection z‖ + ‖z‖/2 := by
  have a : X z = X (P.starProjection z) + X (Pᗮ.starProjection z) := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [a]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  exact ((X*Pᗮ.starProjection).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right cut (norm_nonneg _)).trans_eq (by ring))

theorem project_separate (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (left : ‖X x-x‖ ≤ ε) (right : ‖X y-y‖ ≤ ε)
    (room : 8*ε ≤ r) (apart : r ≤ ‖x-y‖) :
    r/4 ≤ ‖P.orthogonalProjectionOnto x - P.orthogonalProjectionOnto y‖ := by
  have a : ‖(x-y)-X (x-y)‖ ≤ ε+ε := by
    rw [norm_sub_rev,map_sub,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add left right)
  have b := norm_le_norm_add_norm_sub (X (x-y)) (x-y)
  rw [norm_sub_rev (X (x-y))] at b
  have c := detected_size small cut (x-y)
  rw [map_sub P.starProjection] at c
  change r/4 ≤ ‖P.starProjection x - P.starProjection y‖
  linarith only [a,b,c,room,apart]

theorem almost_fixed_count {I : Type} {s : Finset I} {f : I → E} {l : ℕ}
    (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*ε ≤ r)
    (unit : ∀ i ∈ s, ‖f i‖ ≤ 1) (moved : ∀ i ∈ s, ‖X (f i)-f i‖ ≤ ε)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖f i-f j‖) :
    s.card ≤ 2^(l*finrank ℝ P) := by
  refine ball_count s (fun i => P.orthogonalProjectionOnto (f i))
    (by positivity : 0 < r/8) fit ?_ ?_
  · intro i hi
    exact (P.norm_starProjection_apply_le _).trans (unit i hi)
  intro i hi j hj ne
  exact le_trans (by linarith : r/8+r/8 ≤ r/4)
    (project_separate small cut (moved i hi) (moved j hj) room (apart i hi j hj ne).le)

end Sketch
end BGT.Gap.Power.Rotations
