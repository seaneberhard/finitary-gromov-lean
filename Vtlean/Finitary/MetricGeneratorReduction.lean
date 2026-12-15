import Vtlean.Finitary.SymmetricGeneratorReduction
import Vtlean.Finitary.WordBallTransport

/-! # Generator reduction with quantitative control of both word metrics -/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- Adding a generator outside the doubled old ball doubles its volume at the
next radius. This uses disjoint translates, without assuming irredundancy. -/
theorem wordBall_double_of_distant_generator (B : Finset G)
    (hsym : ∀ b ∈ B, b⁻¹ ∈ B) {n : ℕ} {s : G}
    (hs : s ∉ wordBall B (n + n)) :
    2 * (wordBall B n).card ≤ (wordBall (insert s (insert s⁻¹ B)) (n + 1)).card := by
  let B' := insert s (insert s⁻¹ B)
  have hBB' : B ⊆ B' := by intro b hb; simp [B', hb]
  have hdis : Disjoint (wordBall B n) ((wordBall B n).image (fun x => x * s)) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    exact (wordBall_disjoint_translate B hsym hs x).elim (fun h => h hx) (fun h => h hy)
  have hsub : wordBall B n ∪ (wordBall B n).image (fun x => x * s) ⊆
      wordBall B' (n + 1) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact wordBall_mono B' (by omega) (wordBall_subset_of_generators_subset hBB' n hy)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact wordBall_mul_mem B' (wordBall_subset_of_generators_subset hBB' n hx)
        (by simp [wordBall, B'])
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)] at hc
  dsimp [B'] at hc
  omega

/-- A volume bound constructs a small symmetric subset that represents every
original generator by a word of length at most `2m`. -/
theorem exists_metric_generating_subset (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {R m : ℕ} (hmR : m ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
      B.card < 2 * m ∧ S ⊆ wordBall B (2 * m) := by
  by_contra h
  have hfail : ∀ B : Finset G, B ⊆ S → (∀ b ∈ B, b⁻¹ ∈ B) →
      B.card < 2 * m → ¬ S ⊆ wordBall B (2 * m) := by
    intro B hBS hsymB hcard hcover
    exact h ⟨B, hBS, hsymB, hcard, hcover⟩
  have hgrowth : ∀ n ≤ m, ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
      B.card ≤ 2 * n ∧ 2 ^ n ≤ (wordBall B n).card := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset S, by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨B, hBS, hsymB, hcardB, hball⟩ := ih (by omega)
      have hout := hfail B hBS hsymB (by omega)
      obtain ⟨s, hsS, hsB⟩ := Finset.not_subset.mp hout
      let B' := insert s (insert s⁻¹ B)
      have hB'S : B' ⊆ S := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hsS
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hsym s hsS
        · exact hBS hb
      have hsymB' : ∀ b ∈ B', b⁻¹ ∈ B' := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp [B']
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp [B']
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsymB b hb))
      have hdistant : s ∉ wordBall B (n + n) :=
        fun hx => hsB (wordBall_mono B (by omega) hx)
      have hdouble := wordBall_double_of_distant_generator B hsymB hdistant
      refine ⟨B', hB'S, hsymB', ?_, ?_⟩
      · have h1 := Finset.card_insert_le s (insert s⁻¹ B)
        have h2 := Finset.card_insert_le s⁻¹ B
        dsimp [B']
        omega
      · rw [pow_succ]
        dsimp [B']
        omega
  obtain ⟨B, hBS, _, _, hball⟩ := hgrowth m le_rfl
  have hb := Finset.card_le_card ((wordBall_subset_of_generators_subset hBS m).trans
    (wordBall_mono S hmR))
  omega

/-- Every word in a set lies in any subgroup containing that set. -/
theorem wordBall_subset_subgroup (B : Finset G) (H : Subgroup G)
    (hB : (B : Set G) ⊆ H) (n : ℕ) : (wordBall B n : Set G) ⊆ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    change x ∈ wordBall B (n + 1) at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp
      (show x ∈ wordBall B n * insert 1 B by simpa [wordBall, pow_succ] using hx)
    apply H.mul_mem (ih ha)
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact H.one_mem
    · exact hB hb

/-- Quantitative metric reduction preserves generation and sandwiches every
word ball, so both upper and lower volume bounds can be transported. -/
theorem exists_metric_generating_subset_with_balls (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R m : ℕ} (hmR : m ≤ R) (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
      Subgroup.closure (B : Set G) = ⊤ ∧ B.card < 2 * m ∧
      S ⊆ wordBall B (2 * m) ∧
      ∀ n : ℕ, wordBall B n ⊆ wordBall S n ∧ wordBall S n ⊆ wordBall B (2 * m * n) := by
  obtain ⟨B, hBS, hsymB, hcardB, hcover⟩ := exists_metric_generating_subset S hsym hmR hvol
  refine ⟨B, hBS, hsymB, ?_, hcardB, hcover, ?_⟩
  · apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    exact fun s hs => wordBall_subset_subgroup B _ Subgroup.subset_closure _ (hcover hs)
  · intro n
    exact ⟨wordBall_subset_of_generators_subset hBS n, wordBall_subset_scaled hcover n⟩

end Vtlean.Finitary
