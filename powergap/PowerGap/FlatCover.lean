/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineRectangles

/-! A neighbourhood of elements with a nearly scalar orbit admits a fine cover in operator norm. -/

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

variable [Nontrivial E]

theorem flat_cover (S : Finset I) (R : I → Rot E) (s : ScalarList J K)
    (V : Rot E)
    (c : ∀ i ∈ S, Commute J (op (V⁻¹*R i)))
    (f : ∀ i ∈ S, FlatPowers J (V⁻¹*R i) (2*H) ε)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 < η) (room : 8/H ≤ η^2)
    (fits : 2+η/4 ≤ 2^l*(η/4)) (le : 10*η ≤ δ) :
    price S R δ ≤ 2^(l*2 + 2*l*(r*finrank ℝ E)) := by
  let F := EuclideanSpace ℝ (Fin r)
  let U := fun i => V⁻¹*R i
  have ex (i : I) : ∃ (u : ℂ) (A : F →L[ℝ] E) (B : E →L[ℝ] F),
      i ∈ S → ‖u‖ = 1 ∧ ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖op (U i)-scaleMatrix J u-A.comp B‖ ≤ η := by
    by_cases h : i ∈ S
    · obtain ⟨u,A,B,k⟩ := flat_factors s (c i h) (f i h) ph nn tiny few pos.le room
      exact ⟨u,A,B,fun _ => k⟩
    exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose u A B y using ex
  let Z := fun i => op (U i)-scaleMatrix J (u i)
  have j := fine_scalars S u (fun i hi => (y i hi).1) pos fits
  have g := fine_products S Z A B pos fits (fun i hi => (y i hi).2)
  have dim : finrank ℝ F = r := finrank_euclideanSpace_fin
  rw [dim] at g
  rw [pow_add]
  refine (joint_cost S (fun i => op (R i)) u Z (σ := 5*η) ?_).trans (Nat.mul_le_mul j g)
  intro i _ k _ za zb
  have b := (scale_difference (scalar_cases s).1 _ _).trans za
  have t : ‖op (U i)-op (U k)‖ ≤ δ := by
    rw [show op (U i)-op (U k) =
      (scaleMatrix J (u i)-scaleMatrix J (u k)) + (Z i-Z k) by unfold Z; abel]
    exact (norm_add_le _ _).trans ((add_le_add b zb).trans (by linarith))
  unfold U at t
  rwa [map_mul op,map_mul op,← mul_sub,op_left] at t

end Sketch
end BGT.Gap.Power.Rotations
