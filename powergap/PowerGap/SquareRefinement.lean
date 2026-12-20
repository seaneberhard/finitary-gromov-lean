/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SquareCount

/-! Refine a coarser net once at the lower dimension. The bound works even if the original separation already exceeds the coarse radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

theorem square_refine (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r)
    (u : ∀ X ∈ a, separation X U ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply square_count units p small sn fit
  · intro Z z
    obtain ⟨V,v,rfl⟩ := mem_image.mp z
    rw [show f V=U⁻¹*V from rfl,relative_norm]
    exact (op_le_separation V U).trans ((mul_le_mul_of_nonneg_left
      (u _ v) (sqrt_nonneg _)).trans radius)
  · intro X x Y y ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    refine low.trans_lt (lt_of_lt_of_le ?_ (separation_le _ _))
    unfold f
    rw [separation_left]
    exact ap V v W w (fun e => ne (congrArg f e))
  intro X x Y y ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp x
  obtain ⟨W,w,rfl⟩ := mem_image.mp y
  have h : (f V)⁻¹*f W = V⁻¹*W := by unfold f; group
  rw [h]
  apply pair _ v _ w (fun e => ne (congrArg f e))
  rw [two_mul]
  exact (separation_tri V U W).trans (add_le_add (u _ v)
    ((separation_symm _ _).le.trans (u _ w)))

theorem square_net (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r) (cp : 0 ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    ∃ b ⊆ a, Apart b (max δ c) ∧
      a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a cp
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun U u V v ne => max_lt (ap U (n.subset u) V (n.subset v) ne)
    (n.apart U u V v ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ u).1) _ ?_
  intro X _
  apply square_refine (U := X) units (ap.restrict (filter_subset _ _)) sn fit low p small radius
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  intro Y y Z z
  exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1

end Sketch
end BGT.Gap.Power.Rotations
