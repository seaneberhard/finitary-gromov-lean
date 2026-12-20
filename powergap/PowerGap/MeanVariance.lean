/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean

/-! Variance around the mean and the number of letters in a ball with small diameter. -/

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

theorem mean_variance [Nontrivial E] (h : a.Nonempty) :
    (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) = 1-meanScore a := by
  simp only [norm_sub_sq_real,point_unit,expect_sub_distrib,← mul_expect,mean_id,expect_const h,
    expect_add_distrib]
  rw [meanScore]
  ring

theorem half_small {I : Type} {s : Finset I}
    {f : I → ℝ} (n : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (p : 0 < r)
    (low : 𝔼 i ∈ s, f i ≤ r/2) :
    ∃ b ⊆ s, s.card ≤ 2*b.card ∧ ∀ i ∈ b, f i ≤ r := by
  classical
  let b := s.filter fun i => f i ≤ r
  refine ⟨b,filter_subset _ _,?_,fun _ x => (mem_filter.mp x).2⟩
  have t := sum_le_sum (s := s) (g := f) (f :=
    fun i => r - (if f i ≤ r then r else 0)) (by
      intro i w
      split_ifs with k
      · rw [sub_self]; exact n i w
      · rw [sub_zero]; exact (not_le.mp k).le)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← card_mul_expect] at t
  have z : (s.card:ℝ)*r ≤ (2*b.card)*r := by
    change (s.card:ℝ)*r - b.card*r ≤ _ at t
    linarith only [t,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) s.card)]
  exact_mod_cast le_of_mul_le_mul_right z p

theorem half_diameter [Nontrivial E] (h : a.Nonempty) (p : 0 < ε)
    (high : 1-meanScore a ≤ ε^2/32) :
    ∃ b ⊆ a, a.card ≤ 2*b.card ∧ ∀ X ∈ b, ∀ Y ∈ b, separation X Y ≤ ε/2 := by
  have k : (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) ≤ (ε/4)^2/2 := by
    rw [mean_variance h]
    linarith only [high]
  obtain ⟨b,sub,n,g⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) k
  have y (X : Rot E) (w : X ∈ b) : ‖point X-frame (rotMean a)‖ ≤ ε/4 :=
    le_of_sq_le_sq (g X w) (by positivity)
  refine ⟨b,sub,n,?_⟩
  intro X x Y z
  exact (norm_sub_le_norm_sub_add_norm_sub _ (frame (rotMean a)) _).trans (by
    rw [norm_sub_rev _ (point Y)]
    linarith only [y X x,y Y z])

end Sketch
end BGT.Gap.Power.Rotations
