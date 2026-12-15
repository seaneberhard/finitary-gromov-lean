import Vtlean.Finitary.NonexhaustionGrowth

/-! # Finite Cayley diameter and growth up to the diameter -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G] [Finite G]

theorem exists_exhausting_wordBall (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : ∃ n : ℕ, ∀ x : G, x ∈ wordBall S n := by
  classical
  let := Fintype.ofFinite G
  refine ⟨Finset.univ.sup (wordLength S hsym hgen), fun x => ?_⟩
  exact (wordLength_le_iff S hsym hgen x _).mp (Finset.le_sup (Finset.mem_univ x))

/-- The least integer radius whose word ball exhausts the finite group. -/
noncomputable def wordDiameter (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : ℕ := by
  classical
  exact Nat.find (exists_exhausting_wordBall S hsym hgen)

theorem wordDiameter_le_iff (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    wordDiameter S hsym hgen ≤ n ↔ ∀ x : G, x ∈ wordBall S n := by
  classical
  constructor
  · intro h x
    exact wordBall_mono S h (Nat.find_spec (exists_exhausting_wordBall S hsym hgen) x)
  · exact Nat.find_min' (exists_exhausting_wordBall S hsym hgen)

/-- Every integer radius up to and including the diameter has at least
`n+1` points. At the diameter use the last strict increase, not nonexhaustion. -/
theorem wordBall_card_ge_of_le_diameter (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {n : ℕ}
    (hn : n ≤ wordDiameter S hsym hgen) : n + 1 ≤ (wordBall S n).card := by
  cases n with
  | zero => simp
  | succ n =>
    have hproper : ∃ x : G, x ∉ wordBall S n := by
      by_contra h
      push Not at h
      have hle := (wordDiameter_le_iff S hsym hgen n).mpr h
      omega
    have hlo := wordBall_card_ge_of_nonexhaustion S hsym hgen hproper
    have hinc := wordBall_card_lt_of_nonexhaustion S hsym hgen hproper
    omega

/-- The trivial real-radius growth bound includes the diameter endpoint. -/
theorem radius_lt_card_wordBall_of_le_diameter (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R : ℝ} (hR : 0 ≤ R) (hdiam : R ≤ wordDiameter S hsym hgen) :
    R < ((wordBall S ⌊R⌋₊).card : ℝ) := by
  have hn : ⌊R⌋₊ ≤ wordDiameter S hsym hgen := by
    exact_mod_cast (Nat.floor_le hR).trans hdiam
  have hc : (⌊R⌋₊ : ℝ) + 1 ≤ (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast wordBall_card_ge_of_le_diameter S hsym hgen hn
  exact (Nat.lt_floor_add_one R).trans_le hc

/-- A nontrivial finite generated group has positive diameter. -/
theorem wordDiameter_pos [Nontrivial G] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    0 < wordDiameter S hsym hgen := by
  by_contra h
  have hfull := (wordDiameter_le_iff S hsym hgen 0).mp (Nat.le_of_not_gt h)
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (by simpa only [wordBall_zero, Finset.mem_singleton] using hfull x)

/-- At the diameter the word ball has the exact cardinality of the group. -/
theorem wordBall_card_diameter (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (wordBall S (wordDiameter S hsym hgen)).card = Nat.card G := by
  classical
  let := Fintype.ofFinite G
  have hfull := (wordDiameter_le_iff S hsym hgen _).mp le_rfl
  have heq : wordBall S (wordDiameter S hsym hgen) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact hfull x
  rw [heq, Finset.card_univ, Nat.card_eq_fintype_card]

end Vtlean.Finitary
