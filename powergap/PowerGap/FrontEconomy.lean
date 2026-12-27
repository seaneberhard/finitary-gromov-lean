/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBudget

/-! Uniform simultaneous estimates for every common lift and every two-sided track on the original labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable [FiniteDimensional ℝ F] [DecidableEq (Rot F)]
  {G : Finset (Rot F)} {C : Finset (F →L[ℝ] F)}

structure Economy (G : Finset (Rot F)) (p n j H : ℕ) : Prop where
  lifts : ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (s : Finset I) (B : I → Rot E) (L : E →ₗᵢ[ℝ] F) (δ : ℝ),
    finrank ℝ E ≤ n → 0 ≤ δ → δ ≤ ((p:ℝ)^110)⁻¹ →
    (∀ i ∈ s, ∃ U ∈ (symmetric G)^p, Shadows L U (B i) δ) →
    price s B (2/2^j) ≤ H
  corners : ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (s : Finset I) (A : I → Rot F) (B : I → Rot E) (L R : E →ₗᵢ[ℝ] F) (δ ρ σ : ℝ),
    s.Nonempty → (∀ i ∈ s, A i ∈ (symmetric G)^p) → Tracks s A B L R δ →
    finrank ℝ F ≤ finrank ℝ E+n → 0 ≤ δ → δ ≤ ((p:ℝ)^110)⁻¹ →
    0 ≤ σ → σ+10*δ+2/2^j ≤ ρ → price s A ρ ≤ H*price s B σ

theorem economy (pilot : CoveredProducts p n H c)
    (cover : LongCover G C l (((l:ℝ)^100)⁻¹)) (num : C.card ≤ 2^c)
    (big : 2 ≤ p) (wide : p^4 ≤ l) (mesh : 8^j ≤ p) :
    Economy G p n j (H^j) := by
  classical
  have pe : (2:ℝ) ≤ p := by exact_mod_cast big
  have m : (8:ℝ)^j ≤ p := by exact_mod_cast mesh
  have len := fit_length big wide mesh (le_refl p)
  have lp := long_precise big wide
  constructor
  · intro I E _ _ _ _ s B L δ dim d small f
    have a : Admits L (s.image B) G p δ := by
      intro X hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact f i hi
    have err := fit_error pe m d small lp
    exact projected_price pilot cover num dim a d
      ((Nat.mul_le_mul_left _ (by omega : p ≤ 2*p)).trans len)
      (le_trans (add_le_add (mul_le_mul_of_nonneg_left
        (by linarith only [d] : δ ≤ 4*δ) (by positivity)) le_rfl) err)
      (fun _ hi => mem_image_of_mem _ hi)
  intro I E _ _ _ s A B L R δ ρ σ ne mem a dim d small sp fit
  have tiny : 2*δ < 1 := by
    have h : (4:ℝ) ≤ (p:ℝ)^110 := (by norm_num : (4:ℝ) ≤ 2^110).trans
      (pow_le_pow_left₀ (by norm_num) pe _)
    have u := small.trans ((inv_le_inv₀ (by linarith only [h]) (by norm_num : (0:ℝ)<4)).mpr h)
    linarith only [u]
  exact corner_price pilot cover num mem ne a dim d tiny len (fit_error pe m d small lp) sp fit

end Front
end BGT.Gap.Power.Rotations
