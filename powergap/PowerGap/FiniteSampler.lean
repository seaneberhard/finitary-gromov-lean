/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.HeavyFibre

/-! Finite probability weights and averages of vector-valued functions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Pool (A : Type) where
  supp : Finset A
  weight : A → ℝ
  pos : ∀ a ∈ supp, 0 ≤ weight a
  total : ∑ a ∈ supp, weight a = 1

namespace Pool

def avg {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) (f : A → W) : W :=
  ∑ a ∈ p.supp, p.weight a • f a

variable (p : Pool A) {W : Type} [AddCommGroup W] [Module ℝ W]

theorem const (x : W) : p.avg (fun _ => x) = x := by
  rw [avg,← sum_smul,p.total,one_smul]

theorem add (f g : A → W) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by
  simp only [avg,smul_add,sum_add_distrib]

theorem sub (f g : A → W) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by
  simp only [avg,smul_sub,sum_sub_distrib]

theorem mul (r : ℝ) (f : A → ℝ) :
    p.avg (fun a => r*f a) = r*p.avg f := by
  simp only [avg,smul_eq_mul,mul_sum,mul_left_comm r]

theorem lin {U : Type} [AddCommGroup U] [Module ℝ U]
    (T : W →ₗ[ℝ] U) (f : A → W) : p.avg (fun a => T (f a)) = T (p.avg f) := by
  simp only [avg,map_sum,map_smul]

theorem left (f : A → V) (x : V) :
    p.avg (fun a => ⟪f a,x⟫) = ⟪p.avg f,x⟫ := by
  simp only [avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem right (x : V) (f : A → V) :
    p.avg (fun a => ⟪x,f a⟫) = ⟪x,p.avg f⟫ := by
  simp only [avg,inner_sum,real_inner_smul_right,smul_eq_mul]

theorem mono {f g : A → ℝ} (h : ∀ a ∈ p.supp, f a ≤ g a) :
    p.avg f ≤ p.avg g := by
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.pos a ha)

theorem bound {f : A → ℝ} {r : ℝ} (h : ∀ a ∈ p.supp, f a ≤ r) :
    p.avg f ≤ r := (p.mono h).trans_eq (p.const r)

theorem witness {f : A → ℝ} {r : ℝ} (h : r < p.avg f) :
    ∃ a ∈ p.supp, r < f a := by
  by_contra! fail
  exact h.not_ge (p.bound fail)

theorem swap (q : Pool B) (f : A → B → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  simp only [avg,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
