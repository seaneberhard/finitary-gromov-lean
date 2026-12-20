/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Record
public import PowerGap.CornerCost

/-! Record a selected domain inside an almost invariant space. The cost is the product of the two dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open ContinuousLinearMap Submodule

variable {I F : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {s : Finset I} {l w : ℕ} {δ ε : ℝ}
  {A : I → Rot F} {P Q : Submodule ℝ F}

theorem record_rectangle (a : Fixed s A Q.starProjection δ) (sub : P ≤ Q)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P * finrank ℝ Q) ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => cornerMap P Q (A i)
  have m := corner_cost P Q s A l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  let y : Q := ⟨v,sub v.prop⟩
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) y) e)
    (compressed_action (a _ hj) y)).trans (by
      rw [show ‖y‖ = ‖v‖ from rfl]
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

end BGT.Gap.Power.Rotations
