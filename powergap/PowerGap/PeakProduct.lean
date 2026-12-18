/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerFilter

/-! Quantitative decay for products and normalized sums of principal minors. -/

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

theorem peak_product (unit : ∀ i ∈ s, |z i| ≤ 1) (sub : r ⊆ s)
    (small : ∀ i ∈ r, |z i| ≤ a) (many : m ≤ r.card)
    (lo : 0 ≤ a) (hi : a ≤ 1) :
    |∏ i ∈ s, z i| ≤ a^m := by
  rw [← prod_sdiff sub,abs_mul]
  have e : |∏ i ∈ s \ r, z i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => unit i (mem_sdiff.mp hi).1)
  have f : |∏ i ∈ r, z i| ≤ a ^ r.card := by
    rw [Finset.abs_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) small
  exact (mul_le_mul e f (abs_nonneg _) (by norm_num)).trans (by
    rw [one_mul]
    exact pow_le_pow_of_le_one lo hi many)

variable [Fintype A]

theorem elem_mean_bound (lim : h ≤ Fintype.card A)
    (all : ∀ s : Finset A, s.card = h → |∏ i ∈ s, z i| ≤ a) :
    |((Fintype.card A).choose h : ℝ)⁻¹*elemSum z h| ≤ a := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  rw [abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d,elemSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have u := sum_le_sum (s := (univ : Finset A).powersetCard h)
    fun s hs => all s (mem_powersetCard.mp hs).2
  simpa only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] using u

theorem filter_decay (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) (bad : Finset A) (size : bad.card + k ≤ h)
    (small : ∀ i ∉ bad, |peakRow q z i| ≤ a) (lo : 0 ≤ a) (hi : a ≤ 1) :
    |powerFilter h q z| ≤ a^k := by
  apply elem_mean_bound lim
  intro s hs
  refine peak_product ?_ (sdiff_subset : s \ bad ⊆ s) ?_ ?_ lo hi
  · intro i _
    rw [peakRow,Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))
  · exact fun i u => small i (mem_sdiff.mp u).2
  · exact le_trans (by omega : k ≤ s.card - bad.card) (le_card_sdiff _ _)

theorem filter_unit (lim : h ≤ Fintype.card A) (unit : ∀ i, |z i| ≤ 1)
    (pos : 0 < q) : |powerFilter h q z| ≤ 1 := by
  apply elem_mean_bound lim
  intro s _
  rw [Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [peakRow,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => peak_le pos (unit i) (unit j))

end Sketch
end BGT.Gap.Power.Rotations
