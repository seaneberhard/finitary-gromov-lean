/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.VolumeCost

/-! Finite layer-cake comparison for two weighted lists. The lists and their supports can be different. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {I J : Type} {s : Finset I} {t : Finset J}
  {m : I → ℝ} {n : J → ℝ}

def residual (c x : ℝ) : ℝ := max (x-c) 0

theorem peel_one (x c w : ℝ) (p : 0 ≤ x) (q : 0 ≤ w) :
    w*residual c x + (if c ≤ x then c*w else 0) ≤ w*x := by
  unfold residual
  split
  next h =>
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact le_of_eq (by ring)
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,zero_add]
    exact mul_nonneg q p

theorem peel_eq (x c w : ℝ) (p : 0 ≤ x) (low : 0 < x → c ≤ x) :
    w*x = w*residual c x + (if c ≤ x then c*w else 0) := by
  unfold residual
  split
  next h =>
    rw [max_eq_left (sub_nonneg.mpr h)]
    ring
  next h =>
    have eq := le_antisymm (le_of_not_gt fun lt => h (low lt)) p
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),eq,mul_zero,zero_add]

theorem weighted_layers {f : I → ℝ} {g : J → ℝ} (pos : ∀ i ∈ s, 0 ≤ m i)
    (pos' : ∀ j ∈ t, 0 ≤ n j) (p : ∀ i ∈ s, 0 ≤ f i) (q : ∀ j ∈ t, 0 ≤ g j)
    (le : ∀ u : ℝ, 0 < u →
      ∑ i ∈ s with u ≤ f i, m i ≤ ∑ j ∈ t with u ≤ g j, n j) :
    ∑ i ∈ s, m i*f i ≤ ∑ j ∈ t, n j*g j := by
  classical
  by_cases h : (s.filter fun i => 0 < f i).Nonempty
  · obtain ⟨i,hi,low⟩ := exists_min_image _ f h
    let c := f i
    have cp : 0 < c := (mem_filter.mp hi).2
    have less : (s.filter fun i => 0 < residual c (f i)).card <
        (s.filter fun i => 0 < f i).card := by
      apply card_lt_card
      refine ⟨?_,fun sub => ?_⟩
      · intro j hj
        obtain ⟨mem,hj⟩ := mem_filter.mp hj
        simp only [residual,lt_max_iff,lt_self_iff_false,or_false] at hj
        exact mem_filter.mpr ⟨mem,by linarith⟩
      · have a := (mem_filter.mp (sub hi)).2
        simp [c,residual] at a
    have prior := weighted_layers (f := fun x => residual c (f x))
      (g := fun x => residual c (g x)) pos pos'
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (by
        intro u up
        have test (x : ℝ) : u ≤ residual c x ↔ u+c ≤ x := by
          rw [residual,le_max_iff,or_iff_left up.not_ge,le_sub_iff_add_le]
        simp only [test]
        exact le _ (add_pos up cp))
    have level := mul_le_mul_of_nonneg_left (le _ cp) cp.le
    rw [sum_filter,sum_filter,Finset.mul_sum,Finset.mul_sum] at level
    simp only [mul_ite,mul_zero] at level
    have all := add_le_add prior level
    rw [← sum_add_distrib,← sum_add_distrib] at all
    refine le_trans (le_of_eq ?_) (all.trans ?_)
    · exact sum_congr rfl fun j hj => peel_eq _ _ _ (p j hj)
        (fun a => low j (mem_filter.mpr ⟨hj,a⟩))
    exact sum_le_sum fun j hj => peel_one _ _ _ (q j hj) (pos' j hj)
  · have eq : ∑ i ∈ s, m i*f i = 0 := sum_eq_zero fun i hi => by
      rw [le_antisymm (le_of_not_gt fun lt => h ⟨_,mem_filter.mpr ⟨hi,lt⟩⟩) (p i hi),mul_zero]
    rw [eq]
    exact sum_nonneg fun j hj => mul_nonneg (pos' _ hj) (q _ hj)
termination_by (s.filter fun i => 0 < f i).card

end BGT.Gap.Power.Rotations
