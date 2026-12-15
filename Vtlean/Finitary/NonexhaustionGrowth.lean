import Vtlean.Finitary.SymmetricGeneratorReduction

/-! # Linear word-ball growth before exhaustion -/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- If one word ball is closed under the next step, it already contains the
whole generated group. -/
theorem wordBall_exhausted_of_stabilization (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hstable : wordBall S (n + 1) ⊆ wordBall S n) :
    ∀ g : G, g ∈ wordBall S n := by
  have hall : ∀ k : ℕ, wordBall S k ⊆ wordBall S n := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have heq : x = 1 := by simpa using hx
      rw [heq]
      exact wordBall_one_mem S n
    | succ k ih =>
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp
        (show x ∈ wordBall S k * insert 1 S by simpa [wordBall, pow_succ] using hx)
      exact hstable (wordBall_mul_mem S (ih ha) (by simpa [wordBall] using hb))
  intro g
  obtain ⟨k, hk⟩ := exists_mem_wordBall S hsym hgen g
  exact hall k hk

/-- Until exhaustion, each next word ball has strictly larger cardinality. -/
theorem wordBall_card_lt_of_nonexhaustion (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hproper : ∃ g : G, g ∉ wordBall S n) :
    (wordBall S n).card < (wordBall S (n + 1)).card := by
  by_contra h
  have heq := Finset.eq_of_subset_of_card_le (wordBall_mono S (Nat.le_succ n))
    (Nat.le_of_not_gt h)
  obtain ⟨g, hg⟩ := hproper
  exact hg (wordBall_exhausted_of_stabilization S hsym hgen heq.symm.subset g)

/-- A nonexhausted radius-`n` word ball contains at least `n+1` points. -/
theorem wordBall_card_ge_of_nonexhaustion (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {n : ℕ} (hproper : ∃ g : G, g ∉ wordBall S n) :
    n + 1 ≤ (wordBall S n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : ∃ g : G, g ∉ wordBall S n := by
      obtain ⟨g, hg⟩ := hproper
      exact ⟨g, fun hx => hg (wordBall_mono S (Nat.le_succ n) hx)⟩
    have hlow := ih hprev
    have hstrict := wordBall_card_lt_of_nonexhaustion S hsym hgen hprev
    omega

/-- At a nonexhausted real radius the cardinality strictly exceeds the radius,
including when the radius is an integer. -/
theorem radius_lt_card_wordBall_of_nonexhaustion (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R : ℝ} (hproper : ∃ g : G, g ∉ wordBall S ⌊R⌋₊) :
    R < ((wordBall S ⌊R⌋₊).card : ℝ) := by
  have hc : (⌊R⌋₊ : ℝ) + 1 ≤ (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast wordBall_card_ge_of_nonexhaustion S hsym hgen hproper
  exact (Nat.lt_floor_add_one R).trans_le hc

/-- Polynomial growth at a nonexhausted radius has degree strictly greater than one. -/
theorem one_lt_degree_of_nonexhaustion (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R⌋₊) : 1 < d := by
  by_contra h
  have hpow : R ^ d ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (le_of_not_gt h)
  exact (not_lt_of_ge (hvol.trans hpow))
    (radius_lt_card_wordBall_of_nonexhaustion S hsym hgen hproper)

/-- The degree-induction nonexhaustion test at `R^4` supplies the same strict
degree bound at the smaller growth radius `R`. -/
theorem one_lt_degree_of_fourth_power_nonexhaustion (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (4 : ℝ)⌋₊) : 1 < d := by
  apply one_lt_degree_of_nonexhaustion S hsym hgen hR hvol
  obtain ⟨g, hg⟩ := hproper
  refine ⟨g, fun hx => hg (wordBall_mono S ?_ hx)⟩
  apply Nat.floor_mono
  simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 : ℝ) ≤ 4)

end Vtlean.Finitary
