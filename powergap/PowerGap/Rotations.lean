/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceProducts

/-! Symmetric products in the orthogonal group obtained from a failed induction step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Module BGT.Walks

set_option exponentiation.threshold 25000000

variable {L m k z p n J b : ℕ}

/-- The purely orthogonal packing problem. The centers can be assumed
separated as well, a restriction supplied by the group argument. -/
def RotationPacking (p n H : ℕ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (W : Finset (E ≃ₗᵢ[ℝ] E)) (B : Finset (E →L[ℝ] E)),
    finrank ℝ E ≤ n → B.card ≤ 2^(n^2) →
    (∀ U ∈ W, ∀ V ∈ W, U ≠ V → 1/2000 < ‖op U - op V‖) →
    (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → 1/1000 < ‖X-Y‖) →
    (∀ U ∈ (symmetric W)^p, ∃ X ∈ B, ‖op U - X‖ ≤ ((p:ℝ)^100)⁻¹) →
    W.card < H

theorem rotation_precision (big : 64 ≤ L) (hp : 0 < p) (le : p ≤ L) :
    ((L:ℝ)^1599)⁻¹ ≤ 1/4000 ∧
    (p:ℝ)*(2*((L:ℝ)^1599)⁻¹) + ((L:ℝ)^1599)⁻¹ ≤ ((p:ℝ)^100)⁻¹ := by
  have a : 64 ≤ (L:ℝ) := by exact_mod_cast big
  have lp : 0 < (L:ℝ) := by linarith
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have f : (p:ℝ) ≤ L := by exact_mod_cast le
  constructor
  · field_simp
    have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) a 2
    have e := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 1599)
    linarith only [d,e]
  have q : 2*(p:ℝ)+1 ≤ (L:ℝ)^2 := by nlinarith
  calc
    _ = (2*(p:ℝ)+1) * ((L:ℝ)^1599)⁻¹ := by ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      refine (mul_le_mul q (pow_le_pow_left₀ pp.le f 100) (by positivity)
        (sq_nonneg _)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by decide)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E →L[ℝ] E)] {A B : Finset (E →L[ℝ] E)}

theorem ProductCover.from_rotations {H : ℕ} (h : ProductCover L k p A B)
    (inv : ∀ X ∈ A, ∃ Y ∈ A, ‖X * Y - 1‖ ≤ ((L:ℝ)^1599)⁻¹)
    (big : 64 ≤ L) (hp : 0 < p) (le : p ≤ L) (d : 4*(2*k+4) ≤ n)
    (pack : RotationPacking p n H) : A.card < H := by
  classical
  have pos : 0 ≤ ((L:ℝ)^1599)⁻¹ := by positivity
  have a := rotation_precision big hp le
  have upper : ∀ X ∈ A, ‖X‖ ≤ 1 := fun X hX => h.upper _ (h.sub hX)
  obtain ⟨W,num,sep,close⟩ := rotate pos a.1 upper
    (fun _ hx => h.lower _ (h.sub hx)) (fun _ hx _ hy => h.separate _ (h.sub hx) _ (h.sub hy))
  rw [← num]
  apply pack W B (h.rank.trans (by omega)) _ sep h.separate
  · intro U hu
    obtain ⟨X,hx,ex⟩ := trace_word upper (trace_alphabet pos h.one upper inv close) hu
    obtain ⟨Y,hy,ey⟩ := h.cover _ hx
    refine ⟨Y,hy,?_⟩
    rw [← sub_add_sub_cancel (op U) X Y]
    exact (norm_add_le _ _).trans ((add_le_add ex ey).trans a.2)
  apply h.quadratic.trans
  apply Nat.pow_le_pow_right (by decide)
  simpa only [mul_pow,show (4:ℕ)^2 = 16 by decide] using Nat.pow_le_pow_left d 2

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}

theorem Compression.reciprocal (M : Compression S L k) (s : Alphabet S)
    (big : 64 ≤ L) (len : n ≤ L) [DecidableEq (M.Z.space →L[ℝ] M.Z.space)] :
    ∀ X ∈ (S^n).image M.Z.compress,
      ∃ Y ∈ (S^n).image M.Z.compress, ‖X * Y - 1‖ ≤ ((L:ℝ)^1599)⁻¹ := by
  intro X hx
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
  have hy := inv_power s.inv hxx
  refine ⟨_,mem_image_of_mem _ hy,?_⟩
  have lim := len.trans (Nat.le_self_pow (by decide : 5020 ≠ 0) L)
  have e := compress_pair M.Z (pow_subset_pow_right s.unit lim hxx) lim hy
  rw [mul_inv_cancel,compress_one] at e
  exact e.trans (compress_precision big len).1

theorem Scale.from_rotations (h : Scale L m k z) (hp : 0 < p) (le : p ≤ L)
    (room : 2*J^5021*p + 2*J^5021*p ≤ z) (dim : 4*(2*k+4) ≤ n)
    (bound : RotationPacking p n (J^b)) : Packing L k z J b := by
  classical
  intro G _ _ S s _ _ cap M sep
  obtain ⟨w,r⟩ := h.room
  have a := r.seed_len
  have len : 2*J^5021*p ≤ L := by omega
  obtain ⟨f,eq⟩ := sep.family s h.big cap hp len room
  rw [← eq]
  exact f.from_rotations (M.reciprocal s h.big ((Nat.le_mul_of_pos_right _ hp).trans len))
    h.big hp le dim bound

end BGT.Gap.Power
