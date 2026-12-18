/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShellAmplification

/-! Pass from a fine packing of letters to a coarse packing of words by induction on the number of doublings of the radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}

def Separated (R : I → Rot E) (s : Finset I) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)

omit [DecidableEq (Rot E)] in
theorem partition_step (hr : 0 < ρ)
    (bound : ∀ a ⊆ s, ∀ x ∈ s, (∀ i ∈ a, separation (R i) (R x) ≤ 2*ρ) → a.card ≤ N) :
    ∃ b ⊆ s, Separated R b (2*ρ) ∧ s.card ≤ b.card*N := by
  classical
  obtain ⟨b,sub,ap,cl⟩ := net_exists s (fun i => point (R i)) (show 0 ≤ 2*ρ by positivity)
  refine ⟨b,sub,ap,?_⟩
  rcases s.eq_empty_or_nonempty with e|hs
  · simp [e]
  let : Nonempty I := ⟨hs.choose⟩
  choose! f into near using cl
  rw [card_eq_sum_card_fiberwise into]
  have a : ∀ x ∈ b, (s.filter (fun i => f i = x)).card ≤ N := by
    intro x hx
    refine bound _ (filter_subset _ _) _ (sub hx) ?_
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact near _ (mem_filter.mp hi).1
  simpa only [sum_const,smul_eq_mul] using sum_le_sum a

theorem letter_top (hr : 0 < ρ) (coarse : ε ≤ ρ) (sep : Separated R s ρ)
    (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N) : s.card ≤ N := by
  rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  let f (x : I) := (R i)⁻¹ * R x
  have far : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ < separation (f x) (f y) :=
    fun x hx y hy ne => (sep x hx y hy ne).trans_eq (separation_left _ _ _).symm
  rw [← Apart.card_image hr.le far]
  apply top _ _ ((Apart.image far).mono coarse)
  intro V hV
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
  apply pow_subset_pow_right one le
  rw [pow_one]
  exact diff (mem_image.mpr ⟨(i,x),mem_product.mpr ⟨inc hi,inc hx⟩,rfl⟩)

theorem ladder (hr : 0 < ρ) (first : δ ≤ ρ) (last : ε ≤ 2^j*ρ)
    (sep : Separated R s ρ) (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m)
    (diff : relatives S R ⊆ D) (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N)
    (shell : ∀ u, δ ≤ u → u < ε → ∀ a ⊆ S, ∀ x ∈ S, Separated R a u →
      (∀ i ∈ a, separation (R i) (R x) ≤ 2*u) → a.card ≤ multiplicity N) :
    s.card ≤ N*multiplicity N^j := by
  induction j generalizing s ρ with
  | zero =>
    rw [pow_zero,one_mul] at last
    rw [pow_zero,mul_one]
    exact letter_top hr last sep inc one le diff top
  | succ j ih =>
    by_cases a : ε ≤ ρ
    · refine (letter_top hr a sep inc one le diff top).trans (Nat.le_mul_of_pos_right _ ?_)
      have np := top {1} (singleton_subset_iff.mpr (one_mem_pow one))
        (fun _ hi _ hj ne => (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim)
      rw [card_singleton] at np
      unfold multiplicity
      positivity
    obtain ⟨b,sub,hb,k⟩ := partition_step hr
      (fun f sf i hi u => shell ρ first (lt_of_not_ge a) f (sf.trans inc) i (inc hi)
        (fun x hx y hy => sep x (sf hx) y (sf hy)) u)
    rw [pow_succ,mul_assoc] at last
    rw [pow_succ,← mul_assoc]
    exact k.trans (Nat.mul_le_mul_right _
      (ih (by positivity) (by linarith only [first,hr]) last hb (sub.trans inc)))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
