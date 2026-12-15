import Vtlean.Finitary.WordBalls
import Vtlean.Finitary.Cube
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Bounded conjugators and stabilization of the normal-closure chain -/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Conjugates of the original set by actual words of length at most `n`. -/
def boundedConjugates (S : Finset G) (T : Set G) (n : ℕ) : Set G :=
  {x | ∃ g ∈ wordBall S n, ∃ t ∈ T, x = g * t * g⁻¹}

/-- The subgroup generated at a bounded conjugator radius. -/
def conjugateChain (S : Finset G) (T : Set G) (n : ℕ) : Subgroup G :=
  Subgroup.closure (boundedConjugates S T n)

theorem boundedConjugates_mono (S : Finset G) (T : Set G) : Monotone (boundedConjugates S T) := by
  intro i j hij x hx
  obtain ⟨g, hg, t, ht, rfl⟩ := hx
  exact ⟨g, wordBall_mono S hij hg, t, ht, rfl⟩

theorem conjugateChain_mono (S : Finset G) (T : Set G) : Monotone (conjugateChain S T) :=
  fun _ _ h => Subgroup.closure_mono (boundedConjugates_mono S T h)

theorem subset_boundedConjugates (S : Finset G) (T : Set G) (n : ℕ) :
    T ⊆ boundedConjugates S T n := by
  intro t ht
  exact ⟨1, wordBall_one_mem S n, t, ht, by simp⟩

theorem conjugateChain_le_normalClosure (S : Finset G) (T : Set G) (n : ℕ) :
    conjugateChain S T n ≤ Subgroup.normalClosure T := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨g, hg, t, ht, rfl⟩ := hx
  exact Subgroup.Normal.conj_mem (Subgroup.normalClosure_normal) t (Subgroup.subset_normalClosure ht) g

/-- One generator conjugation increases the conjugator radius by at most one. -/
theorem boundedConjugates_generator_conj (S : Finset G) (T : Set G) (n : ℕ)
    {s x : G} (hs : s ∈ S) (hx : x ∈ boundedConjugates S T n) :
    s * x * s⁻¹ ∈ boundedConjugates S T (n + 1) := by
  obtain ⟨g, hg, t, ht, rfl⟩ := hx
  have hs1 : s ∈ wordBall S 1 := by simpa only [wordBall, pow_one] using (Finset.mem_insert_of_mem hs : s ∈ insert 1 S)
  refine ⟨s * g, ?_, t, ht, ?_⟩
  · simpa only [Nat.add_comm] using wordBall_mul_mem S hs1 hg
  · simp only [mul_inv_rev, mul_assoc]

/-- The same one-step inclusion holds for the generated subgroups. -/
theorem conjugateChain_generator_conj (S : Finset G) (T : Set G) (n : ℕ)
    {s x : G} (hs : s ∈ S) (hx : x ∈ conjugateChain S T n) :
    s * x * s⁻¹ ∈ conjugateChain S T (n + 1) := by
  have hle : conjugateChain S T n ≤
      (conjugateChain S T (n + 1)).comap (MulAut.conj s).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    exact Subgroup.subset_closure (boundedConjugates_generator_conj S T n hs hy)
  exact hle hx

omit [DecidableEq G] in
/-- Invariance under a symmetric generating set implies actual normality. -/
theorem normal_of_generator_conjugation (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (H : Subgroup G)
    (hconj : ∀ s ∈ S, ∀ x ∈ H, s * x * s⁻¹ ∈ H) : H.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  intro s hs
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · exact hconj s hs x
  · intro hx
    simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, inv_mul_cancel, mul_one] using
      hconj s⁻¹ (hsym s hs) (s * x * s⁻¹) hx

/-- A stabilized step is the entire normal closure, not merely an invariant finite ball. -/
theorem conjugateChain_eq_normalClosure_of_stable (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (hstable : conjugateChain S T n = conjugateChain S T (n + 1)) :
    conjugateChain S T n = Subgroup.normalClosure T := by
  have hnormal : (conjugateChain S T n).Normal :=
    normal_of_generator_conjugation S hsym hgen _ (fun s hs x hx =>
      hstable.symm ▸ conjugateChain_generator_conj S T n hs hx)
  let := hnormal
  apply le_antisymm (conjugateChain_le_normalClosure S T n)
  apply Subgroup.normalClosure_le_normal
  exact fun t ht => Subgroup.subset_closure (subset_boundedConjugates S T n ht)

/-- The generators at radius `n` have length at most `L+2n`. -/
theorem boundedConjugates_subset_wordBall (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {L n : ℕ} (hT : T ⊆ (wordBall S L : Set G)) :
    boundedConjugates S T n ⊆ (wordBall S (L + 2 * n) : Set G) := by
  intro x hx
  obtain ⟨g, hg, t, ht, rfl⟩ := hx
  have h := wordBall_mul_mem S (wordBall_mul_mem S hg (hT ht)) (wordBall_inv_mem S hsym hg)
  change g * t * g⁻¹ ∈ wordBall S (L + 2 * n)
  simpa only [show n + L + n = L + 2 * n by omega] using h

/-- The exact radius budget of the ordered cube in the conjugate chain. -/
theorem conjugate_cube_radius_sum (m L : ℕ) :
    ∑ i ∈ Finset.range m, (L + 2 * (i + 1)) = m * (m + L + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- If every step were strict, the actual word ball would contain an oversized cube. -/
theorem exists_conjugateChain_stable (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R m : ℕ} (hT : T ⊆ (wordBall S L : Set G))
    (hrad : m * (m + L + 1) ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ i < m, conjugateChain S T i = conjugateChain S T (i + 1) := by
  classical
  by_contra hnone
  push Not at hnone
  have hex (i : ℕ) (hi : i < m) :
      ∃ x ∈ boundedConjugates S T (i + 1), x ∉ conjugateChain S T i := by
    by_contra h
    push Not at h
    apply hnone i hi
    exact le_antisymm (conjugateChain_mono S T (Nat.le_succ i)) ((Subgroup.closure_le _).mpr h)
  let t (i : ℕ) : G := if hi : i < m then Classical.choose (hex i hi) else 1
  have ht (i : ℕ) (hi : i < m) :
      t i ∈ boundedConjugates S T (i + 1) ∧ t i ∉ conjugateChain S T i := by
    simp only [t, dite_eq_left hi]
    exact Classical.choose_spec (hex i hi)
  have hlength (i : ℕ) (hi : i < m) : wordLength S hsym hgen (t i) ≤ L + 2 * (i + 1) :=
    (wordLength_le_iff S hsym hgen _ _).mpr (boundedConjugates_subset_wordBall S T hsym hT (ht i hi).1)
  have hsum : ∑ i ∈ Finset.range m, wordLength S hsym hgen (t i) ≤ m * (m + L + 1) := by
    rw [← conjugate_cube_radius_sum m L]
    exact Finset.sum_le_sum (fun i hi => hlength i (Finset.mem_range.mp hi))
  have hcard := two_pow_le_card_of_chain (conjugateChain S T) t m (conjugateChain_mono S T)
    (fun i hi => Subgroup.subset_closure (ht i hi).1) (fun i hi => (ht i hi).2)
    (wordLength S hsym hgen) (wordLength_one S hsym hgen) (wordLength_mul_le S hsym hgen)
    (wordBall S R) (fun x hx => (wordLength_le_iff S hsym hgen x R).mp ((hx.trans hsum).trans hrad))
  omega

/-- Generalized Milnor lemma: conjugators of length strictly less than `m`
suffice to generate the actual normal closure. -/
theorem generalized_milnor_normalClosure (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R m : ℕ} (hT : T ⊆ (wordBall S L : Set G))
    (hrad : m * (m + L + 1) ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    Subgroup.closure (boundedConjugates S T (m - 1)) = Subgroup.normalClosure T ∧
      boundedConjugates S T (m - 1) ⊆ (wordBall S (2 * m + L) : Set G) := by
  obtain ⟨i, hi, hstable⟩ := exists_conjugateChain_stable S T hsym hgen hT hrad hvol
  have heq := conjugateChain_eq_normalClosure_of_stable S T hsym hgen i hstable
  constructor
  · apply le_antisymm (conjugateChain_le_normalClosure S T (m - 1))
    rw [← heq]
    exact conjugateChain_mono S T (by omega)
  · intro x hx
    exact wordBall_mono S (by omega : L + 2 * (m - 1) ≤ 2 * m + L)
      (boundedConjugates_subset_wordBall S T hsym hT hx)

/-- Positive step count follows from the volume comparison, even for finite groups. -/
theorem milnor_steps_pos (S : Finset G) {R m : ℕ} (hvol : (wordBall S R).card < 2 ^ m) :
    0 < m := by
  have hc := Finset.card_pos.mpr ⟨1, wordBall_one_mem S R⟩
  by_contra h
  have hm : m = 0 := by omega
  simp only [hm, pow_zero] at hvol
  omega

/-- The bounded-ball formulation is exactly the manuscript's strict word-length condition. -/
theorem mem_boundedConjugates_pred_iff (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {m : ℕ} (hm : 0 < m) (x : G) :
    x ∈ boundedConjugates S T (m - 1) ↔
      ∃ g : G, wordLength S hsym hgen g < m ∧ ∃ t ∈ T, x = g * t * g⁻¹ := by
  constructor
  · rintro ⟨g, hg, t, ht, heq⟩
    exact ⟨g, by have := (wordLength_le_iff S hsym hgen g (m - 1)).mpr hg; omega, t, ht, heq⟩
  · rintro ⟨g, hg, t, ht, heq⟩
    exact ⟨g, (wordLength_le_iff S hsym hgen g (m - 1)).mp (by omega), t, ht, heq⟩

/-- A concrete finite generating set for the normal closure, with the sharper support bound. -/
theorem generalized_milnor_finite_generators (S : Finset G) (T : Set G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R m : ℕ} (hT : T ⊆ (wordBall S L : Set G))
    (hrad : m * (m + L + 1) ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ U : Finset G, (U : Set G) = boundedConjugates S T (m - 1) ∧
      Subgroup.closure (U : Set G) = Subgroup.normalClosure T ∧
      U ⊆ wordBall S (L + 2 * (m - 1)) := by
  classical
  have hb := boundedConjugates_subset_wordBall S T hsym (n := m - 1) hT
  have hf := (wordBall S (L + 2 * (m - 1))).finite_toSet.subset hb
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_, ?_⟩
  · rw [hf.coe_toFinset]
    exact (generalized_milnor_normalClosure S T hsym hgen hT hrad hvol).1
  · intro x hx
    exact hb (hf.mem_toFinset.mp hx)

end Vtlean.Finitary
