/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedNet

/-! A packing of labelled words with weights decreasing in the length. The packing is chosen once for every test function and every letter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Rot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E
abbrev Mark (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := ℕ × Rot E

theorem op_left (U : Rot E) (T : E →L[ℝ] E) : ‖op U * T‖ = ‖T‖ := by
  have h (V : Rot E) (X : E →L[ℝ] E) : ‖op V * X‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op _))
  apply le_antisymm (h _ _)
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] using h U⁻¹ (op U * T)

theorem op_right (U : Rot E) (T : E →L[ℝ] E) : ‖T * op U‖ = ‖T‖ := by
  have h (V : Rot E) (X : E →L[ℝ] E) : ‖X * op V‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_op _))
  apply le_antisymm (h _ _)
  simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using h U⁻¹ (T * op U)

def mdist (x y : Mark E) := ‖op x.2 - op y.2‖

def push (U : Rot E) (x : Mark E) : Mark E := (x.1+1,U*x.2)

theorem push_injective (U : Rot E) : Function.Injective (push U) := by
  intro x y e
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst e : x.1+1 = y.1+1))
    (mul_left_cancel (congrArg Prod.snd e : U*x.2 = U*y.2))

theorem push_isometry (U : Rot E) (x y : Mark E) :
    mdist (push U x) (push U y) = mdist x y := by
  change ‖op (U*x.2)-op (U*y.2)‖ = _
  rw [map_mul,map_mul,← mul_sub,op_left]
  rfl

def weight (q : ℕ) (ε : ℝ) (x : Mark E) : ℝ := (1+ε)^(q-x.1)-1

variable {q : ℕ} {ε ρ : ℝ}

theorem weight_nonneg (ep : 0 ≤ ε) (x : Mark E) : 0 ≤ weight q ε x :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right ep))

theorem weight_step (X : Rot E) (x : Mark E) (p : x.1 < q) :
    weight q ε x = (1+ε)*weight q ε (push X x) + ε := by
  change (1+ε)^(q-x.1)-1 = (1+ε)*((1+ε)^(q-(x.1+1))-1)+ε
  rw [show q-x.1 = (q-(x.1+1))+1 by omega,pow_succ']
  ring

theorem weight_end (x : Mark E) (p : q ≤ x.1) : weight q ε x = 0 := by
  rw [weight,Nat.sub_eq_zero_of_le p,pow_zero,sub_self]

variable [DecidableEq (Rot E)] {A : Finset (Rot E)} {X : Rot E} {x : Mark E}

def marks (A : Finset (Rot E)) (q : ℕ) : Finset (Mark E) :=
  (range (q+1)).biUnion fun j => (A^j).image fun U => (j,U)

theorem mem_marks : x ∈ marks A q ↔ x.1 ≤ q ∧ x.2 ∈ A^x.1 := by
  constructor
  · intro h
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hj),hU⟩
  exact fun h => mem_biUnion.mpr ⟨x.1,mem_range.mpr (Nat.lt_succ_of_le h.1),
    mem_image.mpr ⟨x.2,h.2,rfl⟩⟩

theorem push_mem (hX : X ∈ A) (hx : x ∈ marks A q) (hp : x.1 < q) :
    push X x ∈ marks A q := by
  refine mem_marks.mpr ⟨hp,?_⟩
  change X*x.2 ∈ A^(x.1+1)
  rw [pow_succ']
  exact mem_mul.mpr ⟨X,hX,x.2,(mem_marks.mp hx).2,rfl⟩

theorem initial_weight {s : Finset (Mark E)} (h : Optimal s (marks A q) mdist ρ (weight q ε)) :
    (1+ε)^q - 1 ≤ ∑ x ∈ s, weight q ε x := by
  have a : ((0,1) : Mark E) ∈ marks A q := mem_marks.mpr ⟨Nat.zero_le _,by simp⟩
  simpa [weight] using h.best _ (singleton_subset_iff.mpr a) (by simp [Apart])

end BGT.Gap.Power.Rotations
