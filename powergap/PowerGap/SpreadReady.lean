/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadCover
public import PowerGap.StepLocal

/-! Using the product law in the selected block. The ambient family may be enlarged without requiring it to preserve the exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem ready_spreading (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (one : 1 ∈ H) (inside : ∀ j ∈ law.atoms, j.2⁻¹ ∈ H) :
    ∃ ν : Law E, ν.Short H (2^(t^4)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair (forbidden J K Q) U W (tower t 3)⁻¹ → ∀ b,
        ‖vector (U⁻¹ * W)‖^2 + 4*(tower t 3)⁻¹ ≤ b → StepMix ν b (U⁻¹ * W) := by
  let := Ready.nontrivial p
  let n : ℕ := 2^(t^3)
  have e : (n:ℝ) = tower t 3 := by
    unfold n tower
    push_cast
    rfl
  have lo : (100:ℝ) ≤ (n:ℝ) := e.symm ▸ ((by norm_num : (100:ℝ) ≤ 80000).trans
    (tower_big big 3 (by decide)))
  have size : dR E ≤ (n:ℝ) := by
    rw [e]
    exact (Nat.cast_le.mpr p.dim).trans (polynomial_le_tower big (by decide) _ (by decide))
  have dust : dR E*(tower t 1164810)⁻¹ ≤ ((n:ℝ)^5)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div ((n:ℝ)^5),div_le_div_iff₀ (tower_pos _ _) (pow_pos (by linarith : 0 < (n:ℝ)) 5),
      one_mul]
    refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
    rw [← pow_succ',e]
    exact tower_raise big (by decide) (by omega)
  obtain ⟨ν,z,a⟩ := spreading (n := n) (l := t^3) (by exact_mod_cast lo) rfl
    (by unfold dR at size;exact_mod_cast size) one inside big d.moments p.units (ray_capacity p d) rfl dust
  rw [e] at a
  have high : n^16 ≤ 2^(t^4) := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (by omega : 16 ≤ t)).trans_eq
      (pow_succ t 3).symm)
  refine ⟨ν,?_,a⟩
  intro j hj
  have u := mem_marks.mp (z hj)
  exact mem_marks.mpr ⟨u.1.trans high,u.2⟩
end Sampling

end Sketch
end BGT.Gap.Power.Rotations
