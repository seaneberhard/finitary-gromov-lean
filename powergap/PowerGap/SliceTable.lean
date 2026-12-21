/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceJet

/-! A new digit separates products through the compressed corner alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {s ε δ : ℝ}

theorem SliceJet.apart (u : SliceJet P U A r) (v : SliceJet P V B r)
    (g : ε < ‖A-B‖) (room : δ + 2*r^2 ≤ ε) : δ < ‖op U-op V‖ := by
  have h : A-B = innerCorner P (op U-op V) -
      ((innerCorner P (offset U)-A)-(innerCorner P (offset V)-B)) := by
    rw [offset,offset,innerCorner_sub,innerCorner_sub,innerCorner_sub]
    abel
  rw [h] at g
  have l := g.trans_le ((norm_sub_le _ _).trans
    (add_le_add (innerCorner_norm _ _) (norm_sub_le_of_le u.error v.error)))
  linarith only [l,room]

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}
  {n k m : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}
  {I : Type} {f : I → Rot E}

structure SliceTable (P : Submodule ℝ E) {I : Type} (f : I → Rot E)
    (S : Finset (Rot E)) (H : Submodule ℝ (E →L[ℝ] E)) (r δ : ℝ) : Prop where
  mem : ∀ i, f i ∈ S
  approx : ∀ i, ∃ A ∈ H, SliceJet P (f i) A r
  apart : ∀ i j, i ≠ j → δ < ‖op (f i)-op (f j)‖

omit [DecidableEq (Rot E)] in
theorem slice_digit {i : Fin m} (p : 0 ≤ r) (u : SliceNorm P (offset U) r)
    (v : SliceJet P V A s) :
    SliceJet P (U^(i:ℕ)*V) (((i:ℕ):ℝ) • innerCorner P (offset U) + A) (m*r+s) := by
  refine (((slice_letter u p).pow i).mul v).extend (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) p

theorem SliceTable.step (a : SliceTable P f (S^n) H s δ)
    (one : 1 ∈ S) (mem : U ∈ S) (p : 0 ≤ r) (u : SliceNorm P (offset U) r)
    (o : OutsideSpan H (innerCorner P (offset U)) ε)
    (room : δ+2*((m:ℝ)*r+s)^2 ≤ ε) :
    SliceTable P (fun p : Fin m × I => U^(p.1:ℕ) * f p.2)
      (S^(m+n)) (H ⊔ ℝ ∙ innerCorner P (offset U)) (m*r+s) δ := by
  constructor
  · rintro ⟨i,x⟩
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_right one i.isLt.le (pow_mem_pow mem)) (a.mem x)
  · rintro ⟨i,x⟩
    obtain ⟨Y,hY,j⟩ := a.approx x
    exact ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (i.val:ℝ)
      (show innerCorner P (offset U) ∈ (H ⊔ ℝ ∙ innerCorner P (offset U) : Submodule ℝ (E →L[ℝ] E))
        from (show (ℝ ∙ innerCorner P (offset U) : Submodule ℝ (E →L[ℝ] E)) ≤ H ⊔ ℝ ∙ innerCorner P (offset U) from le_sup_right) (mem_span_singleton_self _)))
      ((show H ≤ H ⊔ ℝ ∙ innerCorner P (offset U) from le_sup_left) hY), slice_digit (i := i) p u j⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  by_cases e : i = j
  · subst j
    exact (a.apart x y fun h => ne (by rw [h])).trans_le (rot_shift_le _ _ _)
  obtain ⟨Y,hY,c⟩ := a.approx x
  obtain ⟨Z,hZ,b⟩ := a.approx y
  exact (slice_digit (i := i) p u c).apart (slice_digit (i := j) p u b)
    (o.digit hY hZ fun h => e (Fin.ext h)) room

end Sketch
end BGT.Gap.Power.Rotations
