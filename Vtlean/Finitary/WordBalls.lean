import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Concrete word balls and word length

For a symmetric generating set `S`, `wordBall S n = (insert 1 S)^n`.
Word length is constructed from these finite balls, not assumed as an interface.
-/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

def wordBall (S : Finset G) (n : ℕ) : Finset G := (insert 1 S) ^ n

@[simp] theorem wordBall_zero (S : Finset G) : wordBall S 0 = {1} := rfl

theorem wordBall_one_mem (S : Finset G) (n : ℕ) : 1 ∈ wordBall S n :=
  Finset.one_mem_pow (Finset.mem_insert_self _ _)

theorem wordBall_mono (S : Finset G) : Monotone (wordBall S) :=
  fun _ _ h => Finset.pow_subset_pow_right (Finset.mem_insert_self _ _) h

theorem wordBall_mul_mem (S : Finset G) {m n : ℕ} {x y : G}
    (hx : x ∈ wordBall S m) (hy : y ∈ wordBall S n) : x * y ∈ wordBall S (m + n) := by
  simpa [wordBall, pow_add] using Finset.mul_mem_mul hx hy

theorem wordBall_inv_mem (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {n : ℕ} {x : G} (hx : x ∈ wordBall S n) : x⁻¹ ∈ wordBall S n := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (show x ∈ wordBall S n * insert 1 S by
        simpa [wordBall, pow_succ] using hx)
      have hb' : b⁻¹ ∈ insert 1 S := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · exact Finset.mem_insert_of_mem (hsym b hb)
      have h := Finset.mul_mem_mul hb' (ih ha)
      simpa [wordBall, ← pow_succ', mul_inv_rev] using h

theorem exists_mem_wordBall (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) : ∃ n, x ∈ wordBall S n := by
  have hx : x ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction (fun s hs => ?_) ?_
    (fun a b _ _ ha hb => ?_) (fun a _ ha => ?_) hx
  · exact ⟨1, by simpa [wordBall] using Finset.mem_insert_of_mem hs⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, wordBall_mul_mem S hm hn⟩
  · obtain ⟨n, hn⟩ := ha
    exact ⟨n, wordBall_inv_mem S hsym hn⟩

noncomputable def wordLength (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) : ℕ :=
  Nat.find (exists_mem_wordBall S hsym hgen x)

theorem mem_wordBall_length (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    x ∈ wordBall S (wordLength S hsym hgen x) :=
  Nat.find_spec (exists_mem_wordBall S hsym hgen x)

theorem wordLength_le_iff (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) (n : ℕ) :
    wordLength S hsym hgen x ≤ n ↔ x ∈ wordBall S n := by
  constructor
  · intro h
    exact wordBall_mono S h (mem_wordBall_length S hsym hgen x)
  · exact Nat.find_min' (exists_mem_wordBall S hsym hgen x)

@[simp] theorem wordLength_one (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : wordLength S hsym hgen 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (wordLength_le_iff S hsym hgen 1 0).mpr (by simp)

theorem wordLength_mul_le (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    wordLength S hsym hgen (x * y) ≤ wordLength S hsym hgen x + wordLength S hsym hgen y :=
  (wordLength_le_iff S hsym hgen _ _).mpr
    (wordBall_mul_mem S (mem_wordBall_length S hsym hgen x) (mem_wordBall_length S hsym hgen y))

@[simp] theorem wordLength_inv (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    wordLength S hsym hgen x⁻¹ = wordLength S hsym hgen x := by
  apply Nat.le_antisymm
  · exact (wordLength_le_iff S hsym hgen _ _).mpr
      (wordBall_inv_mem S hsym (mem_wordBall_length S hsym hgen x))
  · exact (wordLength_le_iff S hsym hgen _ _).mpr
      (by simpa using wordBall_inv_mem S hsym (mem_wordBall_length S hsym hgen x⁻¹))

theorem wordLength_generator_le (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {s : G} (hs : s ∈ S) :
    wordLength S hsym hgen s ≤ 1 :=
  (wordLength_le_iff S hsym hgen s 1).mpr (by simpa [wordBall] using Finset.mem_insert_of_mem hs)

/-- A step changes word length by at most one in either direction. -/
theorem wordLength_step_bounds (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) {s : G} (hs : s ∈ S) :
    wordLength S hsym hgen (x * s) ≤ wordLength S hsym hgen x + 1 ∧
    wordLength S hsym hgen x ≤ wordLength S hsym hgen (x * s) + 1 := by
  have h1 := wordLength_mul_le S hsym hgen x s
  have h2 := wordLength_mul_le S hsym hgen (x * s) s⁻¹
  have hs' := wordLength_generator_le S hsym hgen hs
  simp only [mul_inv_cancel_right, wordLength_inv] at h2
  omega

/-- A point outside the doubled ball gives disjoint right translates. -/
theorem wordBall_disjoint_translate (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {r : ℕ} {g : G} (hg : g ∉ wordBall S (r + r)) (x : G) :
    x ∉ wordBall S r ∨ x * g ∉ wordBall S r := by
  by_cases hx : x ∈ wordBall S r
  · right
    intro hxg
    apply hg
    simpa using wordBall_mul_mem S (wordBall_inv_mem S hsym hx) hxg
  · exact Or.inl hx

/-- If every step more than doubled, the final volume would exceed `2^ℓ`.
This is the finite-scale pigeonhole argument used to choose the cutoff annulus. -/
theorem exists_wordBall_doubling (S : Finset G) (ℓ m : ℕ) (hℓ : 0 < ℓ)
    (hvol : (wordBall S (ℓ * m)).card ≤ 2 ^ ℓ) :
    ∃ i < ℓ, (wordBall S ((i + 1) * m)).card ≤ 2 * (wordBall S (i * m)).card := by
  by_contra h
  push Not at h
  have hgrowth : ∀ k ≤ ℓ, 2 ^ k ≤ (wordBall S (k * m)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        intro hk
        have hp := ih (by omega)
        have hs := h k (by omega)
        rw [pow_succ]
        omega
  have hp := hgrowth (ℓ - 1) (Nat.sub_le _ _)
  have hs := h (ℓ - 1) (by omega)
  have hℓeq : ℓ - 1 + 1 = ℓ := by omega
  rw [hℓeq] at hs
  have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 := by rw [← pow_succ, hℓeq]
  omega

end Vtlean.Finitary
