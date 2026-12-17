/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Baseline

/-! A bound for small radii in any universe, and a conversion from
integer binary logarithms to the natural logarithm of the ball size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {R : ℝ} {n : ℕ}

theorem ball_linear (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G) :
    R < ((ball A R).card : ℝ) := by
  classical
  let S := marking A
  have one : (1 : G) ∈ S := mark_unit A
  have larger (j : ℕ) : (S^j).card < (S^(j+1)).card := by
    apply card_lt_card
    refine ⟨pow_subset_pow_right one (Nat.le_succ j),?_⟩
    intro le
    let E := S^j
    let P := fun y : G => ∀ g ∈ E, g*y ∈ E
    have step (x : G) (hx : x ∈ S) : P x := fun g hg =>
      le (by rw [pow_succ]; exact mul_mem_mul hg hx)
    have mul (a b : G) (ha : P a) (hb : P b) : P (a*b) := by
      intro g hg
      rw [← mul_assoc]
      exact hb _ (ha _ hg)
    have closed (x : G) : P x ∧ P x⁻¹ := by
      have mem : x ∈ Subgroup.closure (S : Set G) := by rw [mark_gen A top]; trivial
      refine Subgroup.closure_induction (p := fun y _ => P y ∧ P y⁻¹) ?_ ?_ ?_ ?_ mem
      · exact fun y hy => ⟨step y hy,step _ (mark_inv A _ hy)⟩
      · simp [P]
      · intro a b _ _ h k
        rw [mul_inv_rev]
        exact ⟨mul _ _ h.1 k.1,mul _ _ k.2 h.2⟩
      intro y _ h
      rw [inv_inv]
      exact h.symm
    have all (x : G) : x ∈ E := by
      have unit : (1 : G) ∈ E := one_mem_pow one
      simpa only [one_mul] using (closed x).1 _ unit
    let : Finite G := Finite.of_surjective (fun x : ↥E => x.val) (fun x => ⟨⟨x,all x⟩,rfl⟩)
    exact nv ⟨⊥,inferInstance,inferInstance⟩
  have low (j : ℕ) : j+1 ≤ (S^j).card := by
    induction j with
    | zero => simp
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (larger j))
  exact (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast low ⌊R⌋₊)

theorem log_budget (large : 4096 ≤ n) :
    2 ≤ Nat.log 2 n + 1 ∧
      6400 * ((Nat.log 2 n:ℝ)+1)^12 ≤ 4^12*(log n)^12 := by
  have low := Nat.log_mono_right (b := 2) large
  rw [show Nat.log 2 4096 = 12 by decide] at low
  refine ⟨by omega,?_⟩
  have pos : 0 < n := by omega
  have b : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  have logs := log_le_log (by positivity) b
  rw [log_pow] at logs
  have two : (12:ℝ) ≤ Nat.log 2 n := by exact_mod_cast low
  have frac : (7:ℝ)/12 ≤ log 2 := by
    rw [show (2:ℝ) = (4/3)*(3/2) by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3),
      one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have bound : (Nat.log 2 n:ℝ) + 1 ≤ (19/10)*log n := by
    linarith [mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg (Nat.log 2 n))]
  calc
    _ ≤ 6400*((19/10)*log n)^12 := by gcongr
    _ = (6400*(19/10)^12)*(log n)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem radius_test (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 1 ≤ R) (bad : 4^12 * (log ((ball A R).card:ℝ))^12 ≤ R) :
    4096 ≤ (ball A R).card := by
  have two : (2:ℝ) ≤ (ball A R).card := by exact_mod_cast size_at_least_two A top nv big
  have half : (1:ℝ)/2 ≤ log ((ball A R).card:ℝ) := by
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) two,
      one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have large : 4096 ≤ R := by
    linarith only [bad,pow_le_pow_left₀ (by norm_num) half 12]
  exact_mod_cast (large.trans (ball_linear A top nv).le)

end BGT.Gap.Power
