/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Sections
public import GrowthGap.MixedMotion

/-! A uniform walk on a short power with large overlaps. It controls any local displacement, even if the original generating set is arbitrarily large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {T : Finset G} {P : Law G}

/-- Uniformity on a slightly enlarged marking. -/
structure Overlap (S : Finset G) (r : ℕ) (P : Law G) : Prop where
  letters : Alphabet S
  pos : 0 < r
  dom : P.dom = S^r
  avg : ∀ f : G → ℝ, (P.dom.card:ℝ) * P.avg f = ∑ x ∈ P.dom, f x
  ratio : 2*(S^(r+1)).card ≤ 3*P.dom.card
  sym : P.Symm

theorem short_overlap (s : Alphabet S) (cap : (S^(2*w+1)).card < 2^w*S.card) :
    ∃ r ≤ 2*w, ∃ P, Overlap S r P := by
  by_contra! bad
  have large (n : ℕ) (np : 0 < n) (nle : n ≤ 2*w) :
      3*(S^n).card < 2*(S^(n+1)).card := by
    by_contra! small
    have a := s.power n
    have ne : (S^n).Nonempty := ⟨1,a.unit⟩
    apply bad n nle (Law.uniform _ ne)
    refine ⟨s,np,rfl,?_,small,Law.uniform_symm ne a.inv⟩
    intro f
    have p : 0 < ((S^n).card:ℝ) := pos_ball s n
    change ((S^n).card:ℝ) * (((S^n).card:ℝ)⁻¹ * _) = _
    rw [← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    rfl
  have grow (j : ℕ) (hj : j ≤ w) : 2^j*S.card ≤ (S^(2*j+1)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := large (2*j+1) (by omega) (by omega)
      have b := large (2*j+1+1) (by omega) (by omega)
      rw [pow_succ',mul_assoc,show 2*(j+1)+1 = 2*j+1+1+1 by omega]
      have c := ih (by omega)
      omega
  exact cap.not_ge (grow w le_rfl)

namespace Overlap
variable (h : Overlap S r P)
include h

theorem alpha : Alphabet P.dom := h.dom.symm ▸ h.letters.power r

theorem sub : S ⊆ P.dom := by
  rw [h.dom]
  exact fun _ hx => in_power h.letters.unit hx h.pos

theorem card_pos : 0 < P.dom.card := Finset.card_pos.mpr ⟨1,h.alpha.unit⟩

theorem typical {f : G → ℝ} (nn : ∀ x ∈ P.dom, 0 ≤ f x) :
    ∃ U ⊆ P.dom, 3*P.dom.card < 4*U.card ∧ ∀ x ∈ U, f x ≤ 8*P.avg f := by
  classical
  let U := P.dom.filter (fun x => f x ≤ 8*P.avg f)
  let B := P.dom.filter (fun x => ¬f x ≤ 8*P.avg f)
  refine ⟨U,filter_subset _ _,?_,fun x hx => (mem_filter.mp hx).2⟩
  have sum : U.card+B.card = P.dom.card :=
    card_filter_add_card_filter_not (s := P.dom) (p := fun x => f x ≤ 8*P.avg f)
  by_contra! bad
  have b : P.dom.card ≤ 8*B.card := by omega
  have ne : B.Nonempty := Finset.card_pos.mp (by have := h.card_pos; omega)
  have sz : ∑ _ ∈ B, 8*P.avg f < ∑ x ∈ B, f x :=
    sum_lt_sum_of_nonempty ne (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  have ub : ∑ x ∈ B, f x ≤ ∑ x ∈ P.dom, f x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => nn x hx)
  rw [sum_const,nsmul_eq_mul] at sz
  rw [← h.avg] at ub
  have e : (P.dom.card:ℝ) ≤ 8*B.card := by exact_mod_cast b
  linarith only [ub,sz,mul_le_mul_of_nonneg_right e (P.ge nn)]

theorem pair {f : G → ℝ} (nn : ∀ x ∈ P.dom, 0 ≤ f x) {x : G} (hx : x ∈ S) :
    ∃ y ∈ P.dom, y*x ∈ P.dom ∧ f y ≤ 8*P.avg f ∧ f (y*x) ≤ 8*P.avg f := by
  obtain ⟨U,sub,size,small⟩ := h.typical nn
  let V := U.image (fun y => y*x)
  have eq : V.card = U.card := card_image_of_injective _ (fun _ _ e => mul_right_cancel e)
  have inc : U ∪ V ⊆ S^(r+1) := by
    intro z hz
    have u : U ⊆ S^r := sub.trans h.dom.le
    rcases mem_union.mp hz with a|a
    · exact h.letters.pad (u a) (by omega)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp a
    rw [pow_succ]
    exact mem_mul.mpr ⟨y,u hy,x,hx,rfl⟩
  have meet : 0 < (U ∩ V).card := by
    have := h.ratio
    have := card_le_card inc
    have := card_union_add_card_inter U V
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp meet
  obtain ⟨hu,hv⟩ := mem_inter.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact ⟨y,sub hy,sub hu,small y hy,small _ hu⟩

end Overlap

end BGT.Gap.Power.Ratio
