/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseDiameter

/-! The phase restriction costs less than one row selection. This statement counts labels, with no restriction on their ambient type. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem phase_cell {I : Type} {s : Finset I} {d : ℕ} (big : 6000001 ≤ t)
    (rank : t^1512396 ≤ d) (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ rowLoss d*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^(t^4))⁻¹ := by
  obtain ⟨u,sub,n,c,q⟩ := complex_cell ne f bd (t^4)
  have a : t^4 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans rank
  have b : t ≤ t^4 := Nat.le_self_pow (by decide) _
  exact ⟨u,sub,n,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show (t^4+3)*2 ≤ 4*d by omega))),q⟩

theorem scalar_part [Nontrivial E] (big : 6000001 ≤ t)
    (rank : t^1512396 ≤ finrank ℝ E) (p : ScalarList J K) (ne : a.Nonempty)
    (high : ∀ Y ∈ a, 1-bias J (X⁻¹*Y) ≤ invPower t 204) :
    ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)*u.card ∧
      ∀ Y ∈ u, ∀ Z ∈ u, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨u,sub,n,c,q⟩ := phase_cell big rank ne
    (fun Y => rotTrace J (X⁻¹*Y)) (fun _ _ => rotTrace_bound p _)
  refine ⟨u,sub,n,c,fun Y y Z z => ?_⟩
  have h := phase_diameter big p (high Y (sub y)) (high Z (sub z)) (q Y y Z z)
  rwa [separation_left] at h

end Sketch
end BGT.Gap.Power.Rotations
