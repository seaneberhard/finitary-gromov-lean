/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceWeight

/-! Use one weighted sum of the derivatives in all skew directions. The coefficients may depend on the point where the derivatives are evaluated. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

def Joined (V : I → I → Rot E) (A : I → I → Rot E → ℝ) (t m : ℕ) (D : ℝ)
    (f : Rot E → ℝ) :=
  ∃ v : I → I → Rot E → ℝ, (∀ i j, RealWord (V i j) t m f (v i j)) ∧
    ∀ U, |∑ i, ∑ j, v i j U * A i j U| ≤ D

theorem Joined.weaken (p : Joined V A t m C u) (l : m ≤ n) (c : C ≤ D) :
    Joined V A t n D u := by
  obtain ⟨w,h,b⟩ := p
  exact ⟨w,fun i j => (h i j).weaken l,fun U => (b _).trans c⟩

theorem joined_const {a : ℝ} (ha : |a| ≤ 1) :
    Joined V A t 0 0 (fun _ => a) := by
  have h := ha.trans (wordBudget_one t 0)
  exact ⟨fun _ _ _ => 0,fun _ _ => ⟨PolyTest.const _ h,Jet.const (by rwa [Real.norm_eq_abs])⟩,
    fun _ => by simp⟩

theorem Joined.mul (p : Joined V A t m C u) (q : Joined V A t n D v)
    (big : 6000001 ≤ t) (a : ∀ U, |u U| ≤ 1) (b : ∀ U, |v U| ≤ 1) :
    Joined V A t (m+n+1) (C+D) (fun U => u U*v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨fun i j U => w i j U*v U+u U*z i j U,
    fun i j => (h i j).mul (k i j) big,fun U => ?_⟩
  simp only [add_mul,sum_add_distrib,mul_right_comm (w _ _ U) (v U),
    mul_assoc (u U),← sum_mul,← mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (c _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a _)).trans (d _)

theorem Joined.sub (p : Joined V A t m C u) (q : Joined V A t m D v)
    (big : 6000001 ≤ t) : Joined V A t (m+1) (C+D) (fun U => u U-v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨fun i j U => w i j U-z i j U,fun i j => (h i j).sub (k i j) big,fun U => ?_⟩
  simp only [sub_mul,sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (c _) (d _))

theorem joined_sum {R : Type} (a : Finset R) {x : R → Rot E → ℝ}
    (p : ∀ r ∈ a, Joined V A t m C (x r)) (c : (a.card:ℝ) ≤ tower t 4) :
    Joined V A t (m+1) (a.card*C) (fun U => ∑ r ∈ a, x r U) := by
  choose! w h b using p
  refine ⟨fun i j U => ∑ r ∈ a, w r i j U,fun i j =>
    real_word_sum a (fun r hr => h r hr i j) c,fun U => ?_⟩
  simp only [sum_mul]
  simp_rw [sum_comm (s := univ) (t := a)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun i hi => b i hi U).trans_eq (by simp)

end Sketch
end BGT.Gap.Power.Rotations
