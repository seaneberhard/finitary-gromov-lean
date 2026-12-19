/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramThread
public import PowerGap.FiberGram

/-! Trace a pair of specified slots, keeping the original domain with its natural normalization. -/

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

def traceAt (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) (x : I → D) :=
  ∑ a, ∑ b, M a b*T (update (update x i a) j b)

def compress (M : D → D → ℝ) (i j : I) : ((I → D) → ℝ) →ₗ[ℝ] (I → D) → ℝ where
  toFun T x := traceAt M i j T x / Fintype.card D
  map_add' := by intro x y; ext; simp [traceAt,mul_add,sum_add_distrib,add_div]
  map_smul' := by intro s x; ext; simp [traceAt,← mul_div_assoc,mul_sum,mul_left_comm]

def term (M : D → D → ℝ) (i j : I) (X : (I → D) → ℝ) (x : I → D) :=
  M (x i) (x j)*X x

def Ignores (i : I) (X : (I → D) → ℝ) := ∀ x a, X (update x i a) = X x

omit [Fintype I] in
theorem ignores_trace (M : D → D → ℝ) (h : i ≠ j) (T : (I → D) → ℝ) :
    Ignores i (traceAt M i j T) ∧ Ignores j (traceAt M i j T) := by
  constructor
  · intro x a; simp only [traceAt,update_idem]
  intro x a
  simp only [traceAt,update_comm h.symm (f := x),update_idem]

theorem trace_dual (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (T : (I → D) → ℝ) (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * ∑ x, T x*term M i j X x =
      ∑ x, traceAt M i j T x * X x := by
  rw [← update_twice i j]
  simp only [term,traceAt,mul_sum,update_of_ne h,update_self,b _ _,a _ _,mul_assoc,
    mul_comm]

theorem term_self (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * energy (term M i j X) = area M * energy X := by
  rw [energy,← update_twice i j,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [area,energy,term,mul_pow,update_of_ne h,update_self,b _ _,a _ _,sum_mul]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
