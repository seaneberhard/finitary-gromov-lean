/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTracePeel

/-! Many sample indices have small error and bounded coefficients at the same time. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A : Type} [Fintype A] {U V : A → Table I} {k l : ℕ}

theorem half (f : A → ℝ) (hz : 0 < a) (hf : ∀ x, 0 ≤ f x)
    (h : ∑ x, f x ≤ 2*a) :
    ∃ s : Finset A, Fintype.card A ≤ 2*s.card ∧
      ∀ x ∈ s, Fintype.card A * f x ≤ 4*a := by
  classical
  let N := Fintype.card A
  let small := fun x => N * f x ≤ 4*a
  let s := univ.filter small
  let t := univ.filter fun x => ¬small x
  refine ⟨s, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have z : s.card+t.card = N := by
    simpa only [card_univ] using card_filter_add_card_filter_not (s := univ) small
  have b : (t.card:ℝ)*(4*a) ≤ N*(2*a) := by
    have h1 : ∀ x ∈ t, 4*a ≤ N*f x := fun _ hx =>
      (lt_of_not_ge (show ¬small _ from (mem_filter.mp hx).2)).le
    have h2 : ∑ x ∈ t, f x ≤ ∑ x, f x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
    simpa only [sum_const, nsmul_eq_mul, ← Finset.mul_sum] using
      (sum_le_sum h1).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h2.trans h) (by positivity))
  have m : 2*t.card ≤ N := by
    have hn : (2:ℝ)*t.card ≤ N := by
      apply le_of_mul_le_mul_right _ hz
      linarith only [b]
    exact_mod_cast hn
  change N ≤ _
  omega

def loadRow (q : Fin l → A → ℝ) (x : A) := ∑ i, q i x ^ 2

theorem load_sum (h : Factors U V l) :
    ∑ x, loadRow h.q x = (l:ℝ) := by
  unfold loadRow
  rw [Finset.sum_comm]
  simp [h.unit]

theorem mark (h : Factors U V l) (hl : l ≤ k) (hb : 0 < b)
    (short : trace (rowGram V) ≤ b) :
    ∃ s : Finset A, Fintype.card A ≤ 2*s.card ∧
      ∀ x ∈ s, (Fintype.card A:ℝ) * pair (V x) (V x) ≤ 4*b ∧
        ∀ i, (Fintype.card A:ℝ) * h.q i x ^ 2 ≤ 4*((k:ℝ)+1) := by
  let K : ℝ := (k:ℝ)+1
  have kp : 0 < K := by unfold K; positivity
  let f := fun x => K*pair (V x) (V x) + b*loadRow h.q x
  have pos (x : A) : 0 ≤ loadRow h.q x := sum_nonneg fun _ _ => sq_nonneg _
  have p (x : A) : 0 ≤ f x := add_nonneg (mul_nonneg kp.le (pair_nonneg _))
      (mul_nonneg hb.le (pos _))
  have pay : ∑ x, f x ≤ 2*(K*b) := by
    simp only [f,sum_add_distrib,← Finset.mul_sum,← trace_samples, load_sum h]
    have lk : (l:ℝ) ≤ K := (show (l:ℝ) ≤ k by exact_mod_cast hl).trans
      (le_add_of_nonneg_right zero_le_one)
    linarith only [mul_le_mul_of_nonneg_left short kp.le, mul_le_mul_of_nonneg_left lk hb.le]
  obtain ⟨s,y,z⟩ := half f (mul_pos kp hb) p pay
  refine ⟨s,y,?_⟩
  intro x hx
  have px := z x hx
  unfold f at px
  constructor
  · apply le_of_mul_le_mul_left _ kp
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
      (mul_nonneg hb.le (pos x))
    linarith only [px,nn]
  · intro i
    apply le_of_mul_le_mul_left _ hb
    have zz : h.q i x ^2 ≤ loadRow h.q x :=
      single_le_sum (f := fun j => h.q j x ^2) (fun _ _ => sq_nonneg _) (mem_univ _)
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
      (mul_nonneg kp.le (pair_nonneg (V x)))
    have ww := mul_le_mul_of_nonneg_left zz
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A)) hb.le)
    change _ ≤ b*(4*K)
    linarith only [px,nn,ww]

end Growth.Sieve
