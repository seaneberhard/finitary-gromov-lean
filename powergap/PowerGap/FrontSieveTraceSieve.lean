/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceFamilies

/-! Incompatibility from the original distance, the local cap and the raw commutator sums. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {j k m : ℕ} [DecidableEq I]

theorem normalize_value (n : ℕ) (pos : 0 < n) :
    (n:ℝ) * (Real.sqrt n)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

/-- Distances in this condition are squared Hilbert–Schmidt distances. -/
def ShortCell {A : Type} (X : A → Table I) (r : ℝ) (m : ℕ) : Prop :=
  ∀ s : Finset A, (∀ x ∈ s, ∀ y ∈ s,
    pair (X x-X y) (X x-X y) ≤ r * Fintype.card I) → s.card ≤ m

/-- Incompatible tests. A list of t large clouds of real orthogonal matrices with
a cap on every small cell cannot have low average squared commutator for all pairs.
The cutoff k is the rank budget. Each coefficient has at most radix k j values. -/
theorem no_long_commuters [Nonempty I] (A : Fin t → Type) [∀ i, Fintype (A i)]
    (X : ∀ i, A i → Table I) (ortho : ∀ i x, Orthogonal (X i x))
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (localCap : ∀ i, ShortCell (X i) (27*c) m)
    (large : ∀ i, 2 * (m * radix k j ^ k) < Fintype.card (A i))
    (off : ∀ i s, i < s → error (X i) (X s) ≤
        (Fintype.card (A i):ℝ) * Fintype.card (A s) * (b*Fintype.card I)) :
    False := by
  let u := fun i => (Real.sqrt (Fintype.card (A i)))⁻¹
  have unit (i) : (Fintype.card (A i):ℝ) * u i ^2 = 1 :=
    normalize_value _ ((Nat.zero_le _).trans_lt (large i))
  have gram (i) := gram_total (unit i) (ortho i)
  refine no_clouds A (fun i => scaleBy (u i) (X i)) hc ha hb small many budget jk scale ?_
    large (fun i => (gram i).1) (fun i => (gram i).2) ?_
  · intro i s h
    apply localCap i s
    intro x hx y hy
    rw [← scale_distance (X i) (unit i) x y]
    exact h x hx y hy
  · intro i r h
    rw [scale_error]
    refine le_trans (mul_le_mul_of_nonneg_left (off i r h) (sq_nonneg _)) ?_
    calc
      _ = ((Fintype.card (A i):ℝ)*u i^2) * ((Fintype.card (A r):ℝ)*u r^2) *
          (b*Fintype.card I) := by ring
      _ ≤ b*Fintype.card I := by rw [unit i, unit r, one_mul, one_mul]

end Growth.Sieve
