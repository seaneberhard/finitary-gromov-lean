/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingScale
public import PowerGap.PackingStep

/-! Growth of separated representatives through successive lengths under one common cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
  {W D : Finset (E ≃ₗᵢ[ℝ] E)} {B : Finset (E →L[ℝ] E)}
  {n H c m p q a b : ℕ}

variable {t r i j l h d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem CenterCover.limit (g : CenterCover W p B)
    (fine : ((p:ℝ)^100)⁻¹ ≤ 1/4000) (hp : a ≤ p)
    (sub : D ⊆ (symmetric W)^a) (sep : Packed D) : D.card ≤ B.card := by
  classical
  have f : ∀ u : D, ∃ X ∈ B, ‖op u.val-X‖ ≤ ((p:ℝ)^100)⁻¹ := by
    intro u
    exact g.2 _ (pow_subset_pow_right (mem_insert_self _ _) hp (sub u.prop))
  choose c mem near using f
  have inj : Function.Injective c := by
    intro x y e
    by_contra ne
    have s := sep _ x.prop _ y.prop (fun h => ne (Subtype.ext h))
    have v := near x
    rw [e] at v
    have a := norm_add_le (op x.val - c y) (c y - op y.val)
    rw [sub_add_sub_cancel,norm_sub_rev (c y) (op y.val)] at a
    linarith only [a,v,near y,s,fine]
  rw [← card_attach,← card_image_of_injective _ inj]
  apply card_le_card
  intro X h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem x

set_option exponentiation.threshold 25000000

def ManyScales (t r d l : ℕ) : Prop :=
  ∀ u : ℕ, t ≤ u → LimitedPacking (2^(u^l)) (u^d) (2^(u^(2*r))) (u^(2*r+4))

theorem CenterCover.grow (g : CenterCover W (2^(t^h)) B)
    (fine : ((↑(2^(t^h) : ℕ):ℝ)^100)⁻¹ ≤ 1/4000)
    (big : 4 ≤ t) (pos : 0 < r) (width : 2*r+1 ≤ t)
    (many : j ≤ t) (room : l+j+2 ≤ h) (ord : l ≤ r)
    (dim : finrank ℝ E ≤ t^d) (sep : Packed W)
    (start : 2^(t^(2*r)) ≤ W.card)
    (test : ManyScales t r d l) (hi : i ≤ j) :
    ∃ u : ℕ, AtScale t r i u ∧ ∃ D ⊆ (symmetric W)^(stageLength t l j i),
      Packed D ∧ 2^(u^(2*r)) ≤ D.card := by
  induction i with
  | zero =>
    refine ⟨t,first_scale _ _,W,?_,sep,start⟩
    rw [stage_start,pow_one]
    exact fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  | succ i ih =>
    obtain ⟨u,a,F,sub,s,k⟩ := ih (by omega)
    obtain ⟨v,b⟩ := find_scale pos width (i+1)
    have q := stage_advance a big ord (by omega : i ≤ j)
    have o := q.trans (stage_fits big many room hi)
    have y := (Nat.le_mul_of_pos_left _ (by unfold stageLength; positivity)).trans o
    obtain ⟨V,w,z,f⟩ := g.step fine (by positivity) y o
      (dim.trans (Nat.pow_le_pow_left a.lower _)) (test u a.lower) sub s k
    refine ⟨v,b,V,w.trans (pow_subset_pow_right (mem_insert_self _ _) q),z,?_⟩
    exact (Nat.pow_le_pow_right (by decide) (a.next b big)).trans f.le

end BGT.Gap.Power.Rotations
