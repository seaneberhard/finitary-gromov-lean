import Vtlean.Finitary.WordBalls

/-! # Word balls under homomorphisms and a change of generators -/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

/-- Images of the actual word balls are exactly the word balls of the image generators. -/
theorem wordBall_image (f : G →* H) (A : Finset G) (n : ℕ) :
    (wordBall A n).image f = wordBall (A.image f) n := by
  simp only [wordBall, Finset.image_pow, Finset.image_insert, map_one]

/-- Replacing each generator by a word of length at most `L` scales ball radii by `L`. -/
theorem wordBall_subset_scaled {A S : Finset G} {L : ℕ}
    (hA : A ⊆ wordBall S L) (n : ℕ) : wordBall A n ⊆ wordBall S (L * n) := by
  have hi : insert 1 A ⊆ wordBall S L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact wordBall_one_mem S L
    · exact hA hx
  simpa only [wordBall, pow_mul] using (Finset.pow_subset_pow_left (n := n) hi)

/-- Volume bounds in the ambient metric transfer to short subgroup generators. -/
theorem wordBall_card_le_of_short_generators {A S : Finset G} {L n R : ℕ}
    (hA : A ⊆ wordBall S L) (hrad : L * n ≤ R) :
    (wordBall A n).card ≤ (wordBall S R).card :=
  Finset.card_le_card ((wordBall_subset_scaled hA n).trans (wordBall_mono S hrad))

end Vtlean.Finitary
