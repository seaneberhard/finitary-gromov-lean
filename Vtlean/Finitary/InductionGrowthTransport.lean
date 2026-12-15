import Vtlean.Finitary.WordBallTransport

/-! # Word balls in a generated subgroup -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite symmetric generating set of an ambient subgroup gives an actual
generating set of that subgroup as a group, with identical word-ball volumes. -/
theorem exists_subgroup_generators_preserving_balls (K : Subgroup G) (T : Finset G)
    (hgen : Subgroup.closure (T : Set G) = K) (hsym : ∀ t ∈ T, t⁻¹ ∈ T) :
    ∃ U : Finset K, (∀ u ∈ U, u⁻¹ ∈ U) ∧ Subgroup.closure (U : Set K) = ⊤ ∧
      U.image K.subtype = T ∧
      ∀ n : ℕ, (wordBall U n).image K.subtype = wordBall T n ∧
        (wordBall U n).card = (wordBall T n).card := by
  classical
  subst K
  let K := Subgroup.closure (T : Set G)
  let U : Finset K := T.subtype (fun x => x ∈ K)
  have hU (x : K) : x ∈ U ↔ (x : G) ∈ T := Finset.mem_subtype
  have himage : U.image K.subtype = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (hU y).mp hy
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, Subgroup.subset_closure hx⟩, (hU _).mpr hx, rfl⟩
  have hballs (n : ℕ) : (wordBall U n).image K.subtype = wordBall T n := by
    rw [wordBall_image, himage]
  refine ⟨U, ?_, ?_, himage, ?_⟩
  · intro u hu
    exact (hU _).mpr (hsym _ ((hU u).mp hu))
  · have hset : (U : Set K) = K.subtype ⁻¹' (T : Set G) := by ext x; exact hU x
    rw [hset]
    exact Subgroup.closure_preimage_eq_top (T : Set G)
  · intro n
    refine ⟨hballs n, ?_⟩
    rw [← Finset.card_image_of_injective _ K.subtype_injective, hballs]

end Vtlean.Finitary
