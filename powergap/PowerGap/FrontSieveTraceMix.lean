/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceDigit

/-! Distance estimate inside one coefficient cell. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A : Type} [Fintype A] {U V : A → Table I} {j k l : ℕ} {x y : A}

theorem three_terms (X Y Z : Table I) :
    pair (X-Y+Z) (X-Y+Z) ≤ 3*(pair X X + pair Y Y + pair Z Z) := by
  simp only [pair,← sum_add_distrib, Finset.mul_sum, Pi.add_apply, Pi.sub_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (X i j+Y i j),sq_nonneg (Y i j+Z i j),sq_nonneg (X i j-Z i j)]

theorem mixture_bound (M : A → Table I) (q : A → ℝ) :
    pair (mixture M q) (mixture M q) ≤ (∑ a, q a ^2) * ∑ a, pair (M a) (M a) := by
  have u (x y : I) : mixture M q x y = ∑ i, q i * M i x y := by
    change coord x y (mixture M q) = _
    rw [mixture,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [← trace_samples,weight_trace]
  rw [pair, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [u,← pow_two]
  exact sum_mul_sq_le_sq_mul_sq _ q (fun i => M i x y)

theorem Factors.spread (h : Factors U V l) (x y : A) :
    U x - U y = V x - V y + mixture h.M (fun i => h.q i x - h.q i y) := by
  rw [h.recovers x,h.recovers y]
  simp only [mixture,sub_smul,sum_sub_distrib]
  rw [add_sub_add_comm]

def tag (k j : ℕ) (q : Fin l → A → ℝ) (x : A) : Fin l → Fin (radix k j) :=
  fun i => digit k j (Real.sqrt (Fintype.card A) * q i x)

theorem tag_diff {q : Fin l → A → ℝ}
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c) (fit : l ≤ k)
    (hx : ∀ i, (Fintype.card A:ℝ) * q i x ^ 2 ≤ 4*((k:ℝ)+1))
    (hy : ∀ i, (Fintype.card A:ℝ) * q i y ^ 2 ≤ 4*((k:ℝ)+1))
    (code : tag k j q x = tag k j q y) :
    (Fintype.card A:ℝ) * (∑ i, (q i x - q i y)^2) ≤ c := by
  have s (i : Fin l) := unit_digit (hx i) (hy i) (congrFun code i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j^2 by positivity)
  refine le_trans ?_ ((show (l:ℝ) ≤ k by exact_mod_cast fit).trans scale)
  simpa only [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using sum_le_sum (s := univ) (fun i _ => s i)

theorem Factors.in_one_cell (h : Factors U V l)
    (hc : 0 ≤ c) (ht : trace (rowGram U) ≤ d)
    (hx : (Fintype.card A:ℝ) * pair (V x) (V x) ≤ 4*(c*d))
    (hy : (Fintype.card A:ℝ) * pair (V y) (V y) ≤ 4*(c*d))
    (near : (Fintype.card A:ℝ) * (∑ i, (h.q i x - h.q i y)^2) ≤ c) :
    (Fintype.card A:ℝ)*pair (U x-U y) (U x-U y) ≤ (27*c)*d := by
  let N : ℝ := Fintype.card A
  let q := fun i => h.q i x - h.q i y
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have cost : N*pair (mixture h.M q) (mixture h.M q) ≤ c*d := by
    refine le_trans (mul_le_mul_of_nonneg_left (mixture_bound h.M q) hn) ?_
    rw [← mul_assoc]
    exact mul_le_mul near (h.price.trans ht) (sum_nonneg fun _ _ => pair_nonneg _) hc
  rw [h.spread]
  refine le_trans (mul_le_mul_of_nonneg_left (three_terms (V x) (V y) (mixture h.M q)) hn) ?_
  change N*_ ≤ _ at hx hy ⊢
  linarith only [hx,hy,cost]

end Growth.Sieve
