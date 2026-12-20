/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationNets

/-! First-order addition of small rotations in operator norm, with a quadratic error in the total length. -/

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

def offset (U : Rot E) := op U - 1

structure RotJet (U : Rot E) (A : E →L[ℝ] E) (r : ℝ) : Prop where
  length : ‖offset U‖ ≤ r
  error : ‖offset U - A‖ ≤ r^2

theorem jet_one : RotJet (1 : Rot E) 0 0 := by
  constructor <;> simp [offset]

theorem jet_letter (a : ‖offset U‖ ≤ r) : RotJet U (offset U) r :=
  ⟨a, by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem RotJet.mul (u : RotJet U A r) (v : RotJet V B s) : RotJet (U*V) (A+B) (r+s) := by
  constructor
  · have e : offset (U*V) = op U * offset V + offset U := by
      rw [offset,offset,offset,map_mul,mul_sub,mul_one]; abel
    rw [e,add_comm r s]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans v.length)) u.length)
  have e : offset (U*V) - (A+B) =
      (offset U - A) + (offset V - B) + offset U * offset V := by
    simp only [offset,map_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add u.error v.error)) ((norm_mul_le _ _).trans
      (mul_le_mul u.length v.length (norm_nonneg _) ((norm_nonneg _).trans u.length)))).trans ?_)
  linarith only [mul_nonneg ((norm_nonneg _).trans u.length) ((norm_nonneg _).trans v.length)]

theorem RotJet.pow (u : RotJet U A r) (n : ℕ) : RotJet (U^n) ((n:ℝ) • A) (n*r) := by
  induction n with
  | zero => simpa using (jet_one (E := E))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact ih.mul u

theorem RotJet.extend (u : RotJet U A r) (rs : r ≤ s) : RotJet U A s :=
  ⟨u.length.trans rs,u.error.trans (pow_le_pow_left₀ ((norm_nonneg _).trans u.length) rs _)⟩

end Sketch
end BGT.Gap.Power.Rotations
