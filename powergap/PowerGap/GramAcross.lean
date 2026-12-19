/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMirror
public import PowerGap.GramHide
public import PowerGap.GramThread

/-! A cross pairing of the projected matrix is controlled by two smaller purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [DecidableEq D] in
theorem cross_sum (M : D → D → ℝ) (f g : D → A → ℝ) :
    (∑ a, ∑ b, M a b * ∑ z, f a z*g b z) =
      ∑ a, ∑ z, (∑ b, M a b*g b z) * f a z := by
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => by ring

set_option maxHeartbeats 800000 in
omit [Fintype I] [DecidableEq D] in
theorem mirror_cross (hi : i ∈ s) (hj : j ∈ s)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ)
    (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inr ⟨j,hj⟩) (mirror (pair T T)) w =
      pair (thread A M ∘ removeRow hj T) (removeRow hi T)
        (peel D hj (w ∘ Sum.inr)).2 (peel D hi (w ∘ Sum.inl)).2 := by
  have g {k : I} (e : k ∈ s) (x : s → D) (a : D) :
      update x ⟨k,e⟩ a = (peel D e).symm (a,(peel D e x).2) :=
    (peel D e).eq_symm_apply.mpr (peel_update e x a)
  simp only [traceAt,mirror,(mirrorR _ _ _).1,(mirrorL _ _ _).1,
    (mirrorR _ _ _).2,(mirrorL _ _ _).2,pair,Function.comp_apply,
    thread,LinearMap.coe_mk,AddHom.coe_mk,removeRow,Fintype.sum_prod_type]
  simp only [g]
  exact cross_sum M (fun a => T ((peel D hi).symm (a,(peel D hi (w ∘ Sum.inl)).2)))
    (fun b => T ((peel D hj).symm (b,(peel D hj (w ∘ Sum.inr)).2)))

theorem across [Nonempty D] (hi : i ∈ s) (hj : j ∈ s) (T : (I → D) → ℝ)
    (q : Finset D) (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*energy (compress M (Sum.inl ⟨i,hi⟩) (Sum.inr ⟨j,hj⟩) (doubled q s T)) ≤
      r*(pureCut q (s.erase j) T + pureCut q (s.erase i) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (peel D hi) (peel D hj)).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
  have w := cross_cost M p cost (removeRow hj (table q s T)) (removeRow hi (table q s T))
  refine le_trans ?_ (w.trans (mul_le_mul_of_nonneg_left
    (add_le_add (remove_cost hj q T) (remove_cost hi q T)) p.le))
  refine le_of_eq (congrArg (fun x : ℝ => 2*x) (compress_area (e := e) _ (fun w => ?_)))
  exact congrArg (fun x : ℝ => x/Fintype.card D) (mirror_cross hi hj (table q s T) M w)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
