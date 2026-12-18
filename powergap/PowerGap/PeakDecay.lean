/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PeakProduct

/-! A near coincidence of q-th powers suppresses an entire determinant at many separated arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

theorem peak_far {x y : ℝ} (p : 0 < q) (far : u ≤ |x-y|)
    (pos : 0 < u) (near : |turnCos q x-turnCos q y| ≤ a*u) :
    |anglePeak q x y| ≤ a := by
  have d : 1 ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast p)
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d)).trans ?_
  apply le_of_mul_le_mul_right _ pos
  rw [← turnSlope_eq,abs_mul,mul_comm] at near
  exact (mul_le_mul_of_nonneg_left far (abs_nonneg _)).trans near

variable [Fintype A]

theorem pk_row_small (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (i : A)
    (near : ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |peakRow q z i| ≤ a^m := by
  let t := univ.filter fun j => u ≤ |z i-z j|
  have q₀ : m ≤ (t \ bad).card :=
    le_trans (Nat.le_sub_of_add_le sep) (le_card_sdiff _ _)
  have hu : ∀ j ∈ t, u ≤ |z i-z j| := fun j hj => (Finset.mem_filter.mp hj).2
  exact peak_product (fun j _ => peak_le p (unit i) (unit j)) (subset_univ (t \ bad))
    (fun j hj => peak_far p (hu j (Finset.mem_sdiff.mp hj).1) pos
      (near j (mem_sdiff.mp hj).2)) q₀ lo hi

theorem filter_kill (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1) (p : 0 < q)
    (pos : 0 < u) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bad : Finset A) (few : bad.card + k ≤ h)
    (near : ∀ i ∉ bad, ∀ j ∉ bad, |turnCos q (z i)-turnCos q (z j)| ≤ a*u)
    (sep : ∀ i, m + bad.card ≤ (univ.filter fun j => u ≤ |z i-z j|).card) :
    |powerFilter h q z| ≤ a^(m*k) := by
  rw [pow_mul]
  refine filter_decay lim unit p bad few (fun i good => ?_) (pow_nonneg lo _)
    (pow_le_one₀ lo hi)
  exact pk_row_small unit p pos lo hi bad i (near i good) (sep i)

end Sketch
end BGT.Gap.Power.Rotations
