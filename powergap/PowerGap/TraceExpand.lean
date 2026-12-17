/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceDisk

/-! For a matrix commuting with the first imaginary unit only the first two scalar coordinates are needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}
variable {B D : E →L[ℝ] E}

theorem missing_terms (s : ScalarList J K) (c : J*M = M*J) :
    tau (adjoint K*M) = 0 ∧ tau (adjoint (J*K)*M) = 0 := by
  have a := scalar_cases s
  have e : adjoint (J*K) = -(J*K) := unit_skew s 3 (by decide)
  rw [scalar_skew a.2.1,e,neg_mul,neg_mul,map_neg,map_neg,neg_eq_zero,neg_eq_zero]
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,b⟩
  · simp
  · simp
  exact ⟨tau_invisible j b c,tau_invisible j (by rw [mul_assoc,b,mul_neg]) c⟩

theorem complex_expand (s : ScalarList J K) (c : J*M = M*J) (e : J*B = B*J)
    (D : E →L[ℝ] E) :
    ∑ i, (tau (adjoint (units4 J K i)*M) : ℂ) * ctau J (B*units4 J K i*D) =
      ctau J M * ctau J (B*D) := by
  obtain ⟨h,w⟩ := missing_terms s c
  simp only [Fin.sum_univ_succ,units4,Matrix.cons_val_zero,Matrix.cons_val_succ,
    adj_id,one_mul,mul_one,h,w,Complex.ofReal_zero,zero_mul,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rcases (scalar_cases s).1 with rfl|j
  · simp [ctau_zero]
  rw [← e,mul_assoc J B D,ctau_imaginary j,← mul_assoc,← add_mul]
  have a : (tau M:ℂ) + (tau (adjoint J*M):ℂ)*Complex.I = ctau J M := by
    apply Complex.ext <;> simp [ctau]
  rw [a]

theorem pair_expand (s : ScalarList J K) (c : J*M = M*J) (e : J*B = B*J)
    (D : E →L[ℝ] E) :
    (⟨∑ i, tracePair (units4 J K i) B M D,
      ∑ i, tracePair (units4 J K i) (adjoint J*B) M D⟩ : ℂ) =
    ctau J M * ctau J (B*D) := by
  rw [← complex_expand s c e]
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,ctau_re,tracePair]
  simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,ctau_im,tracePair,mul_assoc]

theorem commute_adj (c : Commute J X) (h : adjoint J = -J) : Commute J (adjoint X) := by
  have a := congrArg adjoint c.eq
  rw [transpose_mul,transpose_mul,h,mul_neg,neg_mul,neg_inj] at a
  exact a.symm

theorem commute_spun (c : Commute J (op U)) (h : adjoint J = -J) (z : Commute J Z) :
    Commute J (spun Z U) :=
  (c.mul_right z).mul_right (commute_adj c h)

theorem ctau_swap (s : ScalarList J K) (x : Commute J X) (Y : E →L[ℝ] E) (k : ℕ) :
    ctau J ((Y*X)^k) = ctau J ((X*Y)^k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ (Y*X),← mul_assoc,← alt_reverse,← ctau_cycle x.eq
      (scalar_skew (scalar_cases s).1),alt_power]

theorem ctau_alt (s : ScalarList J K) (y : Commute J Y) (X : E →L[ℝ] E) (k : ℕ) :
    ctau J (altWord X Y k) = ctau J (Y*(Y*X)^k) := by
  rw [alt_reverse,← ctau_cycle y.eq (scalar_skew (scalar_cases s).1)]

end Sketch
end BGT.Gap.Power.Rotations
