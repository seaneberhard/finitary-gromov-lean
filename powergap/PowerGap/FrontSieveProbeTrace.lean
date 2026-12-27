/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeMean
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Bounding centered words by expansion against an arbitrary orthogonal factor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {X Y : Matrix I I ℝ} {u : I → ℝ}

structure IsRot (X : Matrix I I ℝ) : Prop where
  rows : X*Xᵀ = 1
  cols : Xᵀ*X = 1

theorem IsRot.one (I : Type) [Fintype I] [DecidableEq I] :
    IsRot (1 : Matrix I I ℝ) := by constructor <;> simp

theorem IsRot.mul (x : IsRot X) (y : IsRot Y) : IsRot (X*Y) := by
  constructor
  · rw [transpose_mul,mul_assoc,← mul_assoc Y,y.rows,one_mul,x.rows]
  · rw [transpose_mul,mul_assoc,← mul_assoc Xᵀ,x.cols,one_mul,y.cols]

theorem IsRot.flip (x : IsRot X) : IsRot Xᵀ := by
  constructor
  · rw [transpose_transpose,x.cols]
  · rw [transpose_transpose,x.rows]

theorem IsRot.bounded (x : IsRot X) : |X.trace| ≤ Fintype.card I := by
  have row (i : I) : (∑ j, X i j * X i j) = 1 := by
    have v := congrArg (fun M : Matrix I I ℝ => M i i) x.rows
    simpa [Matrix.mul_apply] using v
  have diag (i : I) : |X i i| ≤ 1 := by
    have w := single_le_sum (s := univ) (f := fun j => X i j * X i j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    rw [row] at w
    exact abs_le.mpr ⟨by nlinarith only [w,sq_nonneg (X i i + 1)],
      by nlinarith only [w,sq_nonneg (X i i - 1)]⟩
  change |∑ i, X i i| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => diag i)

def centered (U : A → Matrix I I ℝ) (x : A) :=
  ∑ y, ((U x+(U x)ᵀ)-(U y+(U y)ᵀ))

omit [DecidableEq I] [Fintype I] in
theorem centered_zero (U : A → Matrix I I ℝ) : ∑ x, centered U x = 0 := by
  unfold centered
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun _ y : A => U y + (U y)ᵀ),sub_self]

omit [DecidableEq I] [Fintype I] in
theorem centered_symm (U : A → Matrix I I ℝ) (x : A) :
    (centered U x)ᵀ = centered U x := by
  simp only [centered,transpose_sum,transpose_sub,transpose_add,transpose_transpose,add_comm]

theorem product_bound (U : A → Matrix I I ℝ) (p : ∀ x, IsRot (U x))
    (f : Fin n → A) (X : Matrix I I ℝ) (x : IsRot X) :
    |(X * word fun i => centered U (f i)).trace| ≤
      Fintype.card I * (4*(Fintype.card A:ℝ))^n := by
  induction n generalizing X with
  | zero => simpa [word] using x.bounded
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let M := word fun i => centered U (g i)
    let C := (Fintype.card I:ℝ)*(4*(Fintype.card A:ℝ))^n
    have h (Y : Matrix I I ℝ) (v : IsRot Y) :
        |(X*Y*M).trace| ≤ C := ih g _ (x.mul v)
    have one (a b : A) :
        |(X*((U a+(U a)ᵀ)-(U b+(U b)ᵀ))*M).trace| ≤ 4*C := by
      simp only [mul_sub,sub_mul,mul_add,add_mul,trace_add,trace_sub]
      have w := abs_le.mp (h _ (p a))
      have z := abs_le.mp (h _ (p a).flip)
      have v := abs_le.mp (h _ (p b))
      have r := abs_le.mp (h _ (p b).flip)
      apply abs_le.mpr
      constructor <;> linarith only [w.1,w.2,z.1,z.2,v.1,v.2,r.1,r.2]
    rw [word_head,← mul_assoc]
    change |(X * centered U (f 0) * M).trace| ≤ _
    rw [centered,Finset.mul_sum,Finset.sum_mul,trace_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun b _ => one (f 0) b)).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,pow_succ]
    unfold C
    exact le_of_eq (by ring)

end Sample
end Growth.Sieve
