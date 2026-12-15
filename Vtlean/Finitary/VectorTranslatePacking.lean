import Vtlean.Finitary.ProjectedEntropyPacking
import Vtlean.Finitary.WordBallTransport

/-! # Actual vector packing gives disjoint translates and rank-dependent growth drop -/

namespace Vtlean.Finitary

variable {α β : Type*} [DecidableEq β]

/-- Choose exactly one representative of each selected image point. -/
theorem exists_finite_image_representatives (C : Finset α) (F : α → β)
    (I : Finset β) (hI : I ⊆ C.image F) :
    ∃ J : Finset α, J ⊆ C ∧ J.image F = I ∧ Set.InjOn F (J : Set α) ∧ J.card = I.card := by
  classical
  have hrep (u : I) : ∃ x ∈ C, F x = (u : β) := Finset.mem_image.mp (hI u.property)
  choose rep hrepC hrepF using hrep
  let J := Finset.univ.image rep
  have hJC : J ⊆ C := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact hrepC u
  have hinj : Set.InjOn F (J : Set α) := by
    intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    have huv : u = v := Subtype.ext ((hrepF u).symm.trans (hxy.trans (hrepF v)))
    rw [huv]
  have himage : J.image F = I := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hrepF]
      exact u.property
    · intro hz
      refine Finset.mem_image.mpr ⟨rep ⟨z, hz⟩, ?_, hrepF ⟨z, hz⟩⟩
      exact Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩
  exact ⟨J, hJC, himage, hinj, by rw [← himage, Finset.card_image_of_injOn hinj]⟩

variable {G E : Type*} [Group G] [DecidableEq G] [MetricSpace E]

/-- Vector-valued locality and separated image centers make multiplication
injective on the actual product of the finite translate and center sets. -/
theorem mul_injOn_of_vector_locality (A I : Finset G) (F : G → E) {ε σ : ℝ}
    (hgap : 2 * ε < σ)
    (hsep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → σ ≤ dist (F x) (F y))
    (hlocal : ∀ h ∈ A, ∀ x ∈ I, dist (F (h * x)) (F x) ≤ ε) :
    Set.InjOn (fun p : G × G => p.1 * p.2) (A ×ˢ I : Finset (G × G)) := by
  rintro ⟨a, x⟩ hp ⟨b, y⟩ hq heq
  obtain ⟨ha, hx⟩ := Finset.mem_product.mp hp
  obtain ⟨hb, hy⟩ := Finset.mem_product.mp hq
  have hxy : x = y := by
    by_contra hne
    have h1 := hlocal a ha x hx
    have h2 := hlocal b hb y hy
    have ht := dist_triangle (F x) (F (a * x)) (F y)
    change a * x = b * y at heq
    rw [heq] at ht
    rw [dist_comm (F x) (F (b * y))] at ht
    rw [heq] at h1
    linarith [hsep x hx y hy hne]
  change x = y at hxy
  change a * x = b * y at heq
  subst y
  have hab : a = b := mul_right_cancel heq
  subst b
  rfl

/-- Count genuine right translates from vector locality and finite containment. -/
theorem card_mul_le_of_vector_locality (A I B : Finset G) (F : G → E) {ε σ : ℝ}
    (hgap : 2 * ε < σ)
    (hsep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → σ ≤ dist (F x) (F y))
    (hlocal : ∀ h ∈ A, ∀ x ∈ I, dist (F (h * x)) (F x) ≤ ε)
    (hinside : ∀ h ∈ A, ∀ x ∈ I, h * x ∈ B) : A.card * I.card ≤ B.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : G × G => p.1 * p.2) _
    (mul_injOn_of_vector_locality A I F hgap hsep hlocal)
  rintro ⟨h, x⟩ hp
  obtain ⟨hh, hx⟩ := Finset.mem_product.mp hp
  exact hinside h hh x hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An actual separated subset of the projected word-ball image, together with
vector locality, supplies the exact cardinal product required by reduction. -/
theorem projected_wordBall_packing_of_locality
    (ρ : G →* H ≃ₗᵢ[ℝ] H) (k : H) (V : Submodule ℝ H) [CompleteSpace V]
    (S T : Finset G) (I : Finset V) {q N r M : ℕ}
    (hT : T ⊆ wordBall S q) (hI : I ⊆ projectedWordBallImage V ρ S r k)
    (hroom : q * N + r ≤ M) {ε σ : ℝ} (hgap : 2 * ε < σ)
    (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → σ ≤ ‖u - v‖)
    (hlocal : ∀ h ∈ wordBall T N, ∀ x ∈ wordBall S r,
      ‖V.orthogonalProjectionOnto (ρ (h * x) k - k) -
        V.orthogonalProjectionOnto (ρ x k - k)‖ ≤ ε) :
    (wordBall T N).card * I.card ≤ (wordBall S M).card := by
  classical
  let F : G → V := fun g => V.orthogonalProjectionOnto (ρ g k - k)
  have hIF : I ⊆ (wordBall S r).image F := hI
  obtain ⟨J, hJ, hJI, hinj, hcard⟩ := exists_finite_image_representatives (wordBall S r) F I hIF
  rw [← hcard]
  apply card_mul_le_of_vector_locality (wordBall T N) J (wordBall S M) F hgap
  · intro x hx y hy hne
    have hFx : F x ∈ I := by rw [← hJI]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hFy : F y ∈ I := by rw [← hJI]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    simpa only [dist_eq_norm] using hsep (F x) hFx (F y) hFy
      (fun he => hne (hinj hx hy he))
  · intro h hh x hx
    simpa only [dist_eq_norm] using hlocal h hh x (hJ hx)
  · intro h hh x hx
    exact wordBall_mono S hroom (wordBall_mul_mem S (wordBall_subset_scaled hT N hh) (hJ hx))

/-- The rank-dependent image exponent becomes the same growth-degree drop once
the translates fit and their projected evaluation map is locally invariant. -/
theorem projected_wordBall_growth_drop_of_locality
    (ρ : G →* H ≃ₗᵢ[ℝ] H) (k : H) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (S T : Finset G) (I : Finset V) {q N r M : ℕ}
    (hT : T ⊆ wordBall S q) (hI : I ⊆ projectedWordBallImage V ρ S r k)
    (hroom : q * N + r ≤ M) {ε σ radius K d : ℝ} (hgap : 2 * ε < σ)
    (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → σ ≤ ‖u - v‖)
    (hlocal : ∀ h ∈ wordBall T N, ∀ x ∈ wordBall S r,
      ‖V.orthogonalProjectionOnto (ρ (h * x) k - k) -
        V.orthogonalProjectionOnto (ρ x k - k)‖ ≤ ε)
    (hradius : 0 < radius)
    (hsize : radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ))
    (hvol : ((wordBall S M).card : ℝ) ≤ radius ^ d) :
    ((wordBall T N).card : ℝ) ≤ radius ^ (d - (Module.finrank ℝ V : ℝ) / (2432 * K)) := by
  have hpack := projected_wordBall_packing_of_locality ρ k V S T I hT hI hroom hgap hsep hlocal
  have hpackReal : ((wordBall T N).card : ℝ) * (I.card : ℝ) ≤ ((wordBall S M).card : ℝ) := by
    exact_mod_cast hpack
  have hpackR := hpackReal.trans hvol
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hradius ((Module.finrank ℝ V : ℝ) / (2432 * K)))).mp
  calc
    ((wordBall T N).card : ℝ) * radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K))
      ≤ ((wordBall T N).card : ℝ) * (I.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)
    _ ≤ radius ^ d := hpackR
    _ = radius ^ (d - (Module.finrank ℝ V : ℝ) / (2432 * K)) *
        radius ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) := by
      rw [← Real.rpow_add hradius]
      congr 1
      ring

end Vtlean.Finitary
