/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationJet

/-! Changing the last exponent by any nonzero integer moves the linear term outside the earlier span. -/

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

theorem gap_integer {a b : ℕ} (ne : a ≠ b) : 1 ≤ |(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne ne with h|h
  · have p : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith only [p,neg_le_abs ((a:ℝ)-b)]
  have p : (b:ℝ)+1 ≤ a := by exact_mod_cast h
  linarith only [p,le_abs_self ((a:ℝ)-b)]

def OutsideSpan (H : Submodule ℝ (E →L[ℝ] E)) (X : E →L[ℝ] E) (ε : ℝ) :=
  ∀ A ∈ H, ε < ‖X-A‖

variable {X : E →L[ℝ] E}

theorem OutsideSpan.digit (h : OutsideSpan H X ε) (a : A ∈ H) (b : B ∈ H)
    (ne : n ≠ m) : ε < ‖((n:ℝ) • X + A) - ((m:ℝ) • X + B)‖ := by
  let c := (n:ℝ)-m
  have p : 1 ≤ |c| := gap_integer ne
  have nz : c ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one p)
  have e : (n:ℝ) • X + A - ((m:ℝ) • X + B) = c • (X - c⁻¹ • (B-A)) := by
    rw [smul_sub,smul_inv_smul₀ nz,show c=(n:ℝ)-m from rfl,sub_smul]
    abel
  rw [e,norm_smul,Real.norm_eq_abs]
  exact (h _ (H.smul_mem _ (H.sub_mem b a))).trans_le (le_mul_of_one_le_left (norm_nonneg _) p)

theorem RotJet.apart (u : RotJet U A r) (v : RotJet V B r)
    (g : ε < ‖A-B‖) (room : δ + 2*r^2 ≤ ε) : δ < ‖op U-op V‖ := by
  have h : A-B = (op U-op V) - ((offset U-A)-(offset V-B)) := by
    unfold offset; abel
  rw [h] at g
  have p := g.trans_le ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sub_le_of_le u.error v.error)))
  linarith only [p,room]

theorem rot_shift_le (W U V : Rot E) : ‖op U - op V‖ ≤ ‖op (W*U) - op (W*V)‖ := by
  have e : op W⁻¹ * (op (W*U) - op (W*V)) = op U - op V := by
    rw [mul_sub,← map_mul,← map_mul,inv_mul_cancel_left,inv_mul_cancel_left]
  exact e.symm ▸ (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op _))

theorem OutsideSpan.extend [FiniteDimensional ℝ E] (h : OutsideSpan H X ε)
    (e : 0 ≤ ε) (k : finrank ℝ H ≤ n) :
    finrank ℝ (H ⊔ ℝ ∙ X : Submodule ℝ (E →L[ℝ] E)) ≤ n+1 := by
  have nz : X ≠ 0 := by
    have q := e.trans_lt (h _ H.zero_mem)
    rwa [sub_zero,norm_pos_iff] at q
  have w := finrank_sup_add_finrank_inf_eq H (ℝ ∙ X)
  rw [finrank_span_singleton nz] at w
  omega

variable [DecidableEq (Rot E)]

structure JetTable {I : Type} (f : I → Rot E)
    (P : Finset (Rot E)) (H : Submodule ℝ (E →L[ℝ] E)) (r δ : ℝ) : Prop where
  mem : ∀ i, f i ∈ P
  approx : ∀ i, ∃ A ∈ H, RotJet (f i) A r
  apart : ∀ i j, i ≠ j → δ < ‖op (f i)-op (f j)‖

end Sketch
end BGT.Gap.Power.Rotations
