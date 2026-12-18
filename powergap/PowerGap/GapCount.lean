/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapFilter
public import PowerGap.FixedImages

/-! A common counting estimate for the original matrix vectors and their normalized projections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 1200000

theorem minor_degree (big : 600001 ≤ t) (a d : ℕ) :
    2*d*(2*t^a)*({2}:Finset ℕ).card ≤ d*t^(a+1) := by
  rw [card_singleton,mul_one,pow_succ' t a]
  calc
    _ = d*(4*t^a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

variable [Nontrivial E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem SafeFamily.gap_count (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 30000) (small : 150550 ≤ a) (large : a ≤ 151200)
    (cap : j+5 ≤ 85889+a) (room : 2+(a+1) ≤ j)
    (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (lo : j ≤ l) (hi : l ≤ 300000) (angle : l < j+(i+i))
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (close : ∀ x ∈ S, ∀ y ∈ S,
      |⟪v x,v y⟫| ≤ |tau (op ((R x)⁻¹*R y))| + 8*invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have lim : 2*t^a ≤ finrank ℝ E :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 1024)).trans
      (arcThreshold_space_at large big scale.lo scale.lower)
  refine filter_card big finrank_pos scale.max size room lo hi angle S R v unit
    (fun _ hq => by simp only [mem_singleton] at hq; omega)
    (fun _ hq => by simp only [mem_singleton] at hq; omega) lim (minor_degree big a _) ?_
  intro x hx y hy ne
  rcases lt_or_ge (invPower t (i+2)) |tau (op ((R x)⁻¹*R y))| with h|h
  · exact Or.inr ⟨2,mem_singleton_self _,SafePair.gap_filter (p x hx y hy) big scale s b
      (thin x hx y hy ne) h fit small large cap⟩
  exact Or.inl ((close x hx y hy).trans ((add_le_add h le_rfl).trans (gap_room big i)))

end Sketch
end BGT.Gap.Power.Rotations
