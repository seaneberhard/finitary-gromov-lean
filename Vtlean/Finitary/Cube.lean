import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered cubes in subgroup chains

The ordered products are encoded recursively, so no commutativity is assumed.
The length estimate is abstract and applies to word length once that interface is available.
-/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Products `t₀^ε₀ ⋯ tₙ₋₁^εₙ₋₁`, in this order, with each exponent zero or one. -/
def orderedCube (t : ℕ → G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => orderedCube t n ∪ orderedCube t n * {t n}

theorem orderedCube_subset (H : ℕ → Subgroup G) (t : ℕ → G) (n : ℕ)
    (hmono : Monotone H) (ht : ∀ i < n, t i ∈ H (i + 1)) :
    ∀ x ∈ orderedCube t n, x ∈ H n := by
  induction n with
  | zero => simp [orderedCube]
  | succ n ih =>
      have hprev := ih (fun i hi => ht i (by omega))
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hmono (Nat.le_succ n) (hprev x hx)
      · obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
        have hz' : z = t n := Finset.mem_singleton.mp hz
        subst z
        exact (H (n + 1)).mul_mem (hmono (Nat.le_succ n) (hprev y hy)) (ht n (by omega))

/-- The cube lemma: successive new subgroup elements give exactly `2^n` distinct products.
There is no need to assume `H 0 = ⊥`. -/
theorem orderedCube_card (H : ℕ → Subgroup G) (t : ℕ → G) (n : ℕ)
    (hmono : Monotone H) (ht : ∀ i < n, t i ∈ H (i + 1))
    (hout : ∀ i < n, t i ∉ H i) :
    (orderedCube t n).card = 2 ^ n := by
  induction n with
  | zero => simp [orderedCube]
  | succ n ih =>
      have htprev : ∀ i < n, t i ∈ H (i + 1) := fun i hi => ht i (by omega)
      have hprev := orderedCube_subset H t n hmono htprev
      have hdisj : Disjoint (orderedCube t n) (orderedCube t n * {t n}) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_mul.mp hx'
        have hz' : z = t n := Finset.mem_singleton.mp hz
        subst z
        apply hout n (by omega)
        exact ((H n).mul_mem_cancel_left (hprev y hy)).mp (hyz.symm ▸ hprev x hx)
      rw [orderedCube, Finset.card_union_of_disjoint hdisj, Finset.card_mul_singleton,
        ih htprev (fun i hi => hout i (by omega)), pow_succ]
      omega

/-- Subadditive length bounds add along ordered products. -/
theorem orderedCube_length_le (length : G → ℕ) (hone : length 1 = 0)
    (hmul : ∀ x y, length (x * y) ≤ length x + length y)
    (t : ℕ → G) (n : ℕ) :
    ∀ x ∈ orderedCube t n, length x ≤ ∑ i ∈ Finset.range n, length (t i) := by
  induction n with
  | zero => simp [orderedCube, hone]
  | succ n ih =>
      intro x hx
      rw [Finset.sum_range_succ]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (ih x hx).trans (Nat.le_add_right _ _)
      · obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
        have hz' : z = t n := Finset.mem_singleton.mp hz
        subst z
        exact (hmul y (t n)).trans (Nat.add_le_add_right (ih y hy) _)

/-- Counting form used by the generalized Milnor and generator-reduction arguments. -/
theorem two_pow_le_card_of_chain (H : ℕ → Subgroup G) (t : ℕ → G) (n : ℕ)
    (hmono : Monotone H) (ht : ∀ i < n, t i ∈ H (i + 1))
    (hout : ∀ i < n, t i ∉ H i)
    (length : G → ℕ) (hone : length 1 = 0)
    (hmul : ∀ x y, length (x * y) ≤ length x + length y)
    (B : Finset G) (hB : ∀ x, length x ≤ ∑ i ∈ Finset.range n, length (t i) → x ∈ B) :
    2 ^ n ≤ B.card := by
  rw [← orderedCube_card H t n hmono ht hout]
  apply Finset.card_le_card
  intro x hx
  exact hB x (orderedCube_length_le length hone hmul t n x hx)

end Vtlean.Finitary
