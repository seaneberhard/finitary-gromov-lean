import Vtlean.NonVN.WordBall

/-!
# Changing the marking

Exact images and one-way transport under group homomorphisms.
These are used for lifting short representatives through a quotient
and for comparing the varying subgroup markings in the ascent.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S : Finset G} {T : Finset H} {R r : ℝ}

/-- Finite image of a marking, with no global decidability assumption. -/
def markImage (f : G →* H) (S : Finset G) : Finset H := by
  classical
  exact S.image f

@[simp] theorem mem_markImage (f : G →* H) (y : H) :
    y ∈ markImage f S ↔ ∃ x ∈ S, f x = y := by
  classical
  exact Finset.mem_image

@[simp] theorem coe_markImage (f : G →* H) :
    (markImage f S : Set H) = f '' (S : Set G) := by
  ext y
  exact mem_markImage f y

theorem map_gen (f : G →* H) (hf : Function.Surjective f)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (markImage f S : Set H) = ⊤ := by
  rw [coe_markImage, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]

theorem map_ball (f : G →* H) :
    markImage f (ball S R) = ball (markImage f S) R := by
  classical
  simp only [markImage, ball, alphabet, Finset.image_pow, Finset.image_insert,
    Finset.image_union, map_one, Finset.image_inv]

theorem mem_map_ball (f : G →* H) (x : H) :
    x ∈ ball (markImage f S) R ↔ ∃ g ∈ ball S R, f g = x := by
  rw [← map_ball, mem_markImage]

/-- Changing generators costs the product of the two *real* radii,
including the cases when one of them is less than one. -/
theorem transport (f : G →* H) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : ∀ x ∈ S, f x ∈ ball T r) {z : G} (hz : z ∈ ball S R) :
    f z ∈ ball T (r * R) := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hz
  apply ball_mono (mul_le_mul_of_nonneg_left hl hr)
  clear hl hz
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    have hx : f x ∈ ball T r := by
      rcases hw.1 with hx | hx
      · exact h x hx
      · simpa using mem_ball_inv (h _ hx)
    rw [List.prod_cons, map_mul, List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm]
    exact mem_ball_mul hr (by positivity) hx (ih hw.2)

theorem transport_id {U : Finset G} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : S ⊆ ball U r) : ball S R ⊆ ball U (r * R) :=
  fun _ hz => transport (MonoidHom.id G) hr hR (fun _ hx => h hx) hz

theorem card_transport (f : G →* H) (hf : Function.Injective f)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h : ∀ x ∈ S, f x ∈ ball T r) :
    (ball S R).card ≤ (ball T (r * R)).card :=
  Finset.card_le_card_of_injOn f (fun _ hx => transport f hr hR h hx) hf.injOn

/-- A word in a marking contained in a subgroup stays in that subgroup. -/
theorem ball_subset {K : Subgroup G} (h : ∀ x ∈ S, x ∈ K)
    (hR : 0 ≤ R) : ∀ x ∈ ball S R, x ∈ K := by
  intro x hx
  obtain ⟨w,hw,_,rfl⟩ := (mem_ball_iff hR).mp hx
  apply K.list_prod_mem
  intro a ha
  rcases hw a ha with h' | h'
  · exact h a h'
  · exact K.inv_mem_iff.mp (h _ h')

end Vtlean.NonVN
