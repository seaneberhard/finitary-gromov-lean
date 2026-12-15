import Vtlean.Finitary.WordBallTransport
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! # Binary positive words and actual exponential word-ball counting -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- The actual ordered product of the two letters selected by a binary word. -/
def binaryWord (a b : G) : (n : ℕ) → (Fin n → Bool) → G
  | 0, _ => 1
  | n + 1, ε => (if ε 0 then b else a) * binaryWord a b n (fun i => ε i.succ)

@[simp] theorem binaryWord_zero (a b : G) (ε : Fin 0 → Bool) :
    binaryWord a b 0 ε = 1 := rfl

@[simp] theorem binaryWord_succ (a b : G) (n : ℕ) (ε : Fin (n + 1) → Bool) :
    binaryWord a b (n + 1) ε =
      (if ε 0 then b else a) * binaryWord a b n (fun i => ε i.succ) := rfl

/-- Fixed-length binary positive products are distinct. This is a property
of actual products, to be proved by a structural or geometric argument. -/
def BinaryWordsInjective (a b : G) : Prop :=
  ∀ n, Function.Injective (binaryWord a b n)

/-- The actual binary products commute with every group homomorphism. -/
theorem binaryWord_map {H : Type*} [Group H] (f : G →* H) (a b : G)
    (n : ℕ) (ε : Fin n → Bool) :
    f (binaryWord a b n ε) = binaryWord (f a) (f b) n ε := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [binaryWord_succ, map_mul, ih]
      split <;> rfl

/-- Freely distinguishable images in a quotient distinguish their actual preimages. -/
theorem binaryWordsInjective_of_map {H : Type*} [Group H] (f : G →* H)
    {a b : G} (hfree : BinaryWordsInjective (f a) (f b)) :
    BinaryWordsInjective a b := by
  intro n ε δ heq
  apply hfree n
  simpa only [binaryWord_map] using congrArg f heq

/-- Injective group embeddings preserve a proved pair, in particular when
passing from a subgroup to the ambient group. -/
theorem BinaryWordsInjective.map {H : Type*} [Group H] {a b : G}
    (hfree : BinaryWordsInjective a b) (f : G →* H) (hf : Function.Injective f) :
    BinaryWordsInjective (f a) (f b) := by
  intro n ε δ heq
  apply hfree n
  apply hf
  simpa only [binaryWord_map] using heq

/-- A surjective quotient map lifts a proved binary pair to an actual pair upstairs. -/
theorem exists_binaryWordsInjective_of_surjective {H : Type*} [Group H]
    (f : G →* H) (hf : Function.Surjective f) {a b : H}
    (hfree : BinaryWordsInjective a b) : ∃ a' b' : G, BinaryWordsInjective a' b' := by
  obtain ⟨a', ha⟩ := hf a
  obtain ⟨b', hb⟩ := hf b
  refine ⟨a', b', binaryWordsInjective_of_map f ?_⟩
  simpa only [ha, hb] using hfree

variable [DecidableEq G]

/-- Short letters give short actual positive products, without any freeness input. -/
theorem binaryWord_mem_wordBall (S : Finset G) {a b : G} {L : ℕ}
    (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (n : ℕ) (ε : Fin n → Bool) : binaryWord a b n ε ∈ wordBall S (L * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [binaryWord_succ, Nat.mul_succ, Nat.add_comm]
      apply wordBall_mul_mem S
      · split <;> assumption
      · exact ih _

/-- The binary product image inside the actual ambient ball has exactly `2^n` points. -/
theorem binaryWord_image_card {a b : G} (hfree : BinaryWordsInjective a b) (n : ℕ) :
    (Finset.univ.image (binaryWord a b n)).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ (hfree n)]
  simp

/-- Two short freely distinguishable letters force exponential growth in the actual metric. -/
theorem two_pow_le_wordBall_card_of_binaryWords (S : Finset G) {a b : G} {L : ℕ}
    (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hfree : BinaryWordsInjective a b) (n : ℕ) :
    2 ^ n ≤ (wordBall S (L * n)).card := by
  rw [← binaryWord_image_card hfree n]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hx
  exact binaryWord_mem_wordBall S ha hb n ε

/-- The same counting bound holds at every larger natural radius. -/
theorem two_pow_le_wordBall_card_of_binaryWords_radius (S : Finset G)
    {a b : G} {L n R : ℕ} (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hfree : BinaryWordsInjective a b) (hrad : L * n ≤ R) :
    2 ^ n ≤ (wordBall S R).card :=
  (two_pow_le_wordBall_card_of_binaryWords S ha hb hfree n).trans
    (Finset.card_le_card (wordBall_mono S hrad))

omit [DecidableEq G] in
/-- The word-injectivity conclusion already forces the ambient group to be infinite. -/
theorem infinite_of_binaryWords {a b : G} (hfree : BinaryWordsInjective a b) :
    Infinite G := by
  by_contra h
  have : Finite G := not_infinite_iff_finite.mp h
  let _ := Fintype.ofFinite G
  have hcard := Fintype.card_le_of_injective (binaryWord a b (Fintype.card G))
    (hfree (Fintype.card G))
  have hpow : 2 ^ Fintype.card G ≤ Fintype.card G := by
    simpa [Fintype.card_fun] using hcard
  exact (Nat.lt_two_pow_self (n := Fintype.card G)).not_ge hpow

end Vtlean.Finitary
