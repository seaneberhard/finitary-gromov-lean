/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceProjection

/-! Multiplicative first-order approximation on a fixed subspace, with a relative quadratic error. -/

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

variable {s δ ε : ℝ}

structure SliceJet (P : Submodule ℝ E) (U : Rot E) (A : E →L[ℝ] E) (r : ℝ) : Prop where
  positive : 0 ≤ r
  length : SliceNorm P (offset U) r
  error : ‖innerCorner P (offset U) - A‖ ≤ r^2

theorem slice_one (P : Submodule ℝ E) : SliceJet P (1 : Rot E) 0 0 := by
  constructor
  · exact le_rfl
  · intro x _; simp [offset]
  simp [innerCorner,offset]

theorem slice_letter (a : SliceNorm P (offset U) r) (p : 0 ≤ r) :
    SliceJet P U (innerCorner P (offset U)) r :=
  ⟨p,a,by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem SliceJet.mul (u : SliceJet P U A r) (v : SliceJet P V B s) :
    SliceJet P (U*V) (A+B) (r+s) := by
  refine ⟨add_nonneg u.positive v.positive,?_,?_⟩
  · have e : offset (U*V) = op U * offset V + offset U := by
      rw [offset,offset,offset,map_mul,mul_sub,mul_one]; abel
    rw [e,add_comm r s]
    simpa only [one_mul] using (v.length.mul (norm_op U)).add u.length
  have e : offset (U*V) = offset U + offset V + offset U * offset V := by
    simp only [offset,map_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  have g := (u.length.flip (offset_normal U)).cross v.length u.positive v.positive
  rw [e,innerCorner_add,innerCorner_add]
  rw [show innerCorner P (offset U)+innerCorner P (offset V)+innerCorner P (offset U*offset V)-
      (A+B) = (innerCorner P (offset U)-A)+(innerCorner P (offset V)-B)+
      innerCorner P (offset U*offset V) by abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add u.error v.error)) g).trans ?_)
  linarith only [mul_nonneg u.positive v.positive]

theorem SliceJet.pow (u : SliceJet P U A r) (n : ℕ) :
    SliceJet P (U^n) ((n:ℝ) • A) (n*r) := by
  induction n with
  | zero => simpa using (slice_one P)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact ih.mul u

theorem SliceJet.extend (u : SliceJet P U A r) (rs : r ≤ s) : SliceJet P U A s :=
  ⟨u.positive.trans rs,u.length.mono rs,u.error.trans (pow_le_pow_left₀ u.positive rs _)⟩

end Sketch
end BGT.Gap.Power.Rotations
