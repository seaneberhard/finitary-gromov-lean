import Vtlean.NonVN.Series
import Vtlean.NonVN.SmallGrowth

/-!
# Counting infinite factors by products of powers
A quantitative box argument in the ambient group, including its radius cost.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {A K : Subgroup G} {S : Finset G} {r L : ℝ}
open scoped Finset

/-- If translates are distinct modulo A, powers followed by a word in A
are uniquely decodable. The order of multiplication matters. -/
theorem product_inj (A : Subgroup G) (t : G) (n : ℕ) (T : Finset G)
    (hT : ∀ x ∈ T, x ∈ A)
    (hf : ∀ i < n, ∀ j < n, (t ^ i)⁻¹ * t ^ j ∈ A → i = j) :
    Set.InjOn (fun p : ℕ × G => t ^ p.1 * p.2) ↑(Finset.range n ×ˢ T) := by
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj he
  have hi' := Finset.mem_product.mp hi
  have hj' := Finset.mem_product.mp hj
  change t ^ i * x = t ^ j * y at he
  have eq : (t ^ i)⁻¹ * t ^ j = x * y⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
  have e : i = j := hf i (Finset.mem_range.mp hi'.1) j (Finset.mem_range.mp hj'.1)
    (eq.symm ▸ A.mul_mem (hT _ hi'.2) (A.inv_mem (hT _ hj'.2)))
  subst j
  exact Prod.ext rfl (mul_left_cancel he)

/-- An arbitrary number k of the q infinite factors yields a box of side
floor L + 1. This is the product-counting part of the short-series lemma. -/
theorem Series.products {q : ℕ} (s : Series (ball S r) ⊥ K q)
    (hr : 0 ≤ r) (hL : 0 ≤ L) :
    ∀ k : ℕ, k ≤ q → ∃ T : Finset G, T.card = (⌊L⌋₊ + 1) ^ k ∧
      (∀ x ∈ T, x ∈ K) ∧ T ⊆ ball S (k * (L * r)) := by
  classical
  induction s with
  | refl =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ⟨{1},by simp,by simp,by simp⟩
  | @snoc J K q _ step ih =>
    intro k hk
    by_cases h : k ≤ q
    · obtain ⟨T,ht,hj,hb⟩ := ih k h
      exact ⟨T,ht,fun x hx => step.le (hj x hx),hb⟩
    have hi : J.relIndex K = 0 := by
      by_contra ne
      simp [cost,ne] at hk
      exact h hk
    simp [cost,hi] at hk
    have e : k = q + 1 := by omega
    subst k
    obtain ⟨t,ht,cyc⟩ := step.infinite hi
    obtain ⟨T,hT,hj,hb⟩ := ih q le_rfl
    refine ⟨(Finset.range (⌊L⌋₊+1) ×ˢ T).image (fun p : ℕ × G => t ^ p.1 * p.2), ?_, ?_, ?_⟩
    · rw [Finset.card_image_iff.mpr
        (product_inj J t _ T hj (fun _ _ _ _ he => cyc.powers step.normal hi he)),
        Finset.card_product, Finset.card_range, hT, pow_succ']
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact K.mul_mem (K.pow_mem cyc.1 _) (step.le (hj _ (Finset.mem_product.mp hp).2))
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi',hx⟩ := Finset.mem_product.mp hp
      have hle : (i : ℝ) ≤ L :=
        (Nat.le_floor_iff hL).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))
      have hpow : t ^ i ∈ ball S (L * r) := ball_mono
        (mul_le_mul_of_nonneg_right hle hr) (mem_ball_pow hr ht)
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact mem_ball_mul (by positivity) (by positivity) hpow (hb hx)

theorem Series.product_bound {q k : ℕ} (s : Series (ball S r) ⊥ K q)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : k ≤ q) {R : ℝ} (hR : k * (L * r) ≤ R) :
    (⌊L⌋₊ + 1) ^ k ≤ (ball S R).card := by
  obtain ⟨T,ht,_,hb⟩ := s.products hr hL k hk
  exact ht ▸ Finset.card_le_card (hb.trans (ball_mono hR))

/-- The common marking scale multiplied by the short-letter scale fits
inside the original ball. -/
theorem common_short_le {R : ℝ} (hR : 1 ≤ R) : common R * short R ≤ R := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [common,short,← Real.rpow_add hp]
  exact Real.rpow_le_self_of_one_le hR (by norm_num)

/-- An explicit constant suffices for the whole box of exponents. -/
theorem box_fits {R d : ℝ} (hd : 1 ≤ d) (hL : 10 * d ≤ log R)
    (hR : 1 < R) : (⌈2 * d⌉₊ : ℝ) * (common R * short R) ≤ R := by
  have hp : 0 < R := by linarith
  have hk : (⌈2 * d⌉₊ : ℝ) ≤ R ^ (2/5 : ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    apply le_trans _ (Real.add_one_le_exp _)
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * d by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_right hk (by unfold common short; positivity)).trans ?_
  rw [common, short, ← Real.rpow_add hp, ← Real.rpow_add hp]
  norm_num

theorem Series.few_infinite {R d : ℝ} {q : ℕ} (s : Series (ball S (short R)) ⊥ K q)
    (hd : 1 ≤ d) (hR : 1 < R) (hL : 10 * d ≤ log R)
    (hv : ((ball S R).card : ℝ) ≤ R ^ d) : (q : ℝ) < 2 * d := by
  by_contra! h
  let k := ⌈2 * d⌉₊
  have hk : k ≤ q := Nat.ceil_le.mpr h
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
  have hr := (one_lt_short hR).le
  have hc := one_le_common hR.le
  have hp : 0 < R := by linarith
  have hn := s.product_bound (zero_le_one.trans hr) (zero_le_one.trans hc) hk (box_fits hd hL hR)
  have hn' : ((⌊common R⌋₊ : ℝ) + 1) ^ k ≤ ((ball S R).card : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (show 0 < ((⌊common R⌋₊ : ℝ) + 1) ^ k by positivity)
    (hn'.trans hv)
  rw [Real.log_pow, Real.log_rpow hp] at hlog
  have hcl := Real.log_lt_log (zero_lt_one.trans_le hc) (Nat.lt_floor_add_one (common R))
  rw [log_common hR.le] at hcl
  have h1 := mul_lt_mul_of_pos_left hcl hk'
  have h2 := mul_le_mul_of_nonneg_right
    (show 2 * d ≤ (k : ℝ) from Nat.le_ceil _) (Real.log_nonneg hR.le)
  nlinarith

end Vtlean.NonVN
