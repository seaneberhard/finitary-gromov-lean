/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseCell
public import PowerGap.ProjectionRows

/-! An anchor forces approximate involutions with aligned square phases. Retaining a cell preserves a common projection against the original mean. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

theorem anchored_phase {ℓ : ℕ} (fit : ℓ+8 < 366977) (big : 6000001 ≤ t) (rank : t^1899996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L) (bad : ¬ HigherStart t ℓ J L) :
    ∃ X ∈ a, ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)^3*u.card ∧
      (∀ Y ∈ u, meanScore a/2 ≤ ⟪point Y,frame (rotMean a)⟫) ∧
      (∀ Y ∈ u, PhaseClose J (X⁻¹*Y) (invPower t (ℓ+4+100))) ∧
      ∀ Y ∈ u, ∀ Z ∈ u, ‖rotTrace J ((X⁻¹*Z)*(X⁻¹*Z)) -
        rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))‖ ≤ invPower t (ℓ+4+100) := by
  have low : invPower t (ℓ+4) ≤ meanScore a/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact (invPower_gain big (by omega) (by norm_num)).trans hi
  obtain ⟨X,hX,w,sub,n,c,e⟩ := projection_row ne (rowLoss_pos (finrank ℝ E))
    (fun Y _ => point_unit Y) (mean_id a) ((row_small big rank).trans ((invPower_mono big (by omega)).trans low))
  let B := fun Y => rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))
  obtain ⟨u,us,m,d,j⟩ := phase_cell big rank n B (fun _ _ => rotTrace_bound p _)
  refine ⟨X,hX,u,us.trans sub,m,?_,fun _ v => (e _ (us v)).1,?_,?_⟩
  · rw [show rowLoss (finrank ℝ E)^3 =
      rowLoss (finrank ℝ E)*(rowLoss (finrank ℝ E)*rowLoss (finrank ℝ E)) by ring,
      mul_assoc,mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))
  · intro Y hy
    have v := (e Y (us hy)).2
    rw [point,point,frame_pair] at v
    exact phase_bad (b := (ℓ+4)) big p one bad (mem _ hX _ (sub (us hy)))
      (low.trans (v.trans (le_abs_self _)))
  intro Y hy Z hz
  exact (j Z hz Y hy).trans ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
    (polynomial_le_tower big (by omega) _ (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
