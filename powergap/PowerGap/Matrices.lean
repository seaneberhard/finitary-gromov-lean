/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Local

/-! Statement of a purely metric matrix packing problem.
The parameter H is an integer cardinality threshold. The long product
cover and separation assumptions concern the same operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks Module

set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E →L[ℝ] E)]

/-- Near-isometric contractions. The operators in the covering family
are separated even at a fixed resolution. -/
structure ProductCover (L k p : ℕ) (A B : Finset (E →L[ℝ] E)) : Prop where
  rank : finrank ℝ E ≤ 2*k+4
  one : 1 ∈ A
  sub : A ⊆ B
  size : B.card < L^k
  upper : ∀ x ∈ B, ‖x‖ ≤ 1
  lower : ∀ x ∈ B, ∀ v : E, (1-((L:ℝ)^1599)⁻¹)*‖v‖ ≤ ‖x v‖
  separate : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1/1000 < ‖x-y‖
  cover : ∀ x ∈ A^p, ∃ y ∈ B, ‖x-y‖ ≤ ((L:ℝ)^1599)⁻¹

def OperatorPacking (L k p H : ℕ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq (V →L[ℝ] V)]
    (A B : Finset (V →L[ℝ] V)), ProductCover L k p A B → A.card < H

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {L k z m p n f J b : ℕ}

theorem compress_precision (big : 64 ≤ L) (len : n ≤ L) :
    (n:ℝ)*((L:ℝ)^1600)⁻¹ ≤ ((L:ℝ)^1599)⁻¹ ∧ ((L:ℝ)^1599)⁻¹ ≤ 1/1000 := by
  have a : 64 ≤ (L:ℝ) := by exact_mod_cast big
  have pos : 0 < (L:ℝ) := by linarith
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr len : (n:ℝ) ≤ L) (by positivity))
    field_simp
    exact le_rfl
  field_simp
  have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) a 2
  have e := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 1599)
  linarith only [d,e]

namespace Separated

variable {M : Compression S L k} (sep : Separated M z)

include sep

theorem apart (s : Alphabet S) (big : 64 ≤ L) (len : n ≤ L) (room : n+n ≤ z)
    {x y : G} (hx : x ∈ S^n) (hy : y ∈ S^n) (ne : x ≠ y) :
    1/1000 < ‖M.Z.compress x - M.Z.compress y‖ := by
  by_contra! close
  have a := compress_precision big len
  have near := M.Z.compress_near (len.trans (Nat.le_self_pow (by decide) L)) hx hy
    (a.1.trans a.2) close
  exact ne (inv_mul_eq_one.mp (sep _ (mem_power_le s.unit (inv_power s.inv hx) hy room) near))

theorem family [DecidableEq (M.Z.space →L[ℝ] M.Z.space)]
    (s : Alphabet S) (big : 64 ≤ L) (vol : (S^(L^5021)).card < L^k)
    (hp : 0 < p) (len : n*p ≤ L) (room : n*p+n*p ≤ z) :
    ProductCover L k p ((S^n).image M.Z.compress) ((S^(n*p)).image M.Z.compress) ∧
      ((S^n).image M.Z.compress).card = (S^n).card := by
  have le := Nat.le_mul_of_pos_right n hp
  have a := compress_precision big len
  have lim := len.trans (Nat.le_self_pow (by decide : 5020 ≠ 0) L)
  refine ⟨⟨M.Z.dim_space.le.trans M.rank,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact mem_image.mpr ⟨1,one_mem_pow s.unit,compress_one M.Z⟩
  · exact image_mono _ (pow_subset_pow_right s.unit le)
  · exact lt_of_le_of_lt (card_image_le.trans (card_le_card (pow_subset_pow_right s.unit
      (len.trans (Nat.le_self_pow (by decide) L))))) vol
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact M.Z.compress_norm u
  · intro x hx v
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left a.1 1) (norm_nonneg v)).trans
      (compress_lower M.Z lim hu v)
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact sep.apart s big len room hu hv (fun e => ne (congrArg _ e))
  · intro x hx
    obtain ⟨u,hu,b⟩ := compress_products M.Z (le.trans lim) lim hx
    exact ⟨_,mem_image_of_mem _ hu,b.trans (by rw [← Nat.cast_mul]; exact a.1)⟩
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra ne
  have b := sep.apart s big (le.trans len) (by omega) hx hy ne
  rw [eq,sub_self] at b
  apply b.not_ge
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖(0 : M.Z.space)‖ ≤ _
  rw [norm_zero]
  exact mul_nonneg (by norm_num) (norm_nonneg v)

end Separated

theorem Scale.from_operators (h : Scale L m k z) (hp : 0 < p)
    (room : 2*J^5021*p + 2*J^5021*p ≤ z) (bound : OperatorPacking L k p (J^b)) :
    Packing L k z J b := by
  classical
  intro G _ _ S s _ _ cap M sep
  obtain ⟨n,r⟩ := h.room
  have a := r.seed_len
  obtain ⟨f,eq⟩ := sep.family s h.big cap hp (by omega : 2*J^5021*p ≤ L) room
  exact eq ▸ bound _ _ f

/-- The elementary one-scale comparison, to locate the precise cost
of ignoring the product cover in the packing problem. -/
theorem ProductCover.quadratic {A B : Finset (E →L[ℝ] E)} (h : ProductCover L k p A B) :
    B.card ≤ 2^(16*(2*k+4)^2) := by
  have u := norm_packing B (fun x => x) h.upper
    (fun x hx y hy ne => (h.separate x hx y hy ne).le)
  rw [end_dim] at u
  exact u.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.rank 2)))

theorem quadratic_packing {H : ℕ} (high : 2^(16*(2*k+4)^2) < H) :
    OperatorPacking L k p H := by
  intro V _ _ _ _ A B h
  exact lt_of_le_of_lt ((card_le_card h.sub).trans h.quadratic) high

theorem Scale.operator_step (h : Scale L m k z) (hp : 0 < p)
    (small : J ≤ L) (room : 2*J^5021*p + 2*J^5021*p ≤ z)
    (bound : OperatorPacking L k p (J^b)) (ih : Criterion J b) :
    Criterion L k :=
  h.induction_step small (h.from_operators hp room bound) ih

end BGT.Gap.Power
