/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteSampler

/-! Independent finite sampling. Each step adds one new draw on the right. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Pool

def pair (p : Pool A) (q : Pool B) : Pool (A × B) where
  supp := p.supp ×ˢ q.supp
  weight z := p.weight z.1 * q.weight z.2
  pos z hz := mul_nonneg (p.pos _ (mem_product.mp hz).1) (q.pos _ (mem_product.mp hz).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum,q.total,mul_one,p.total]

def single : Pool Unit where
  supp := {()}
  weight _ := 1
  pos _ _ := zero_le_one
  total := by simp

theorem avg_pair {W : Type} [AddCommGroup W] [Module ℝ W]
    (p : Pool A) (q : Pool B) (f : A × B → W) :
    (p.pair q).avg f = p.avg (fun a => q.avg (fun b => f (a,b))) := by
  simp only [avg,pair,sum_product,smul_sum,mul_smul]

theorem avg_single {W : Type} [AddCommGroup W] [Module ℝ W] (f : Unit → W) :
    single.avg f = f () := by simp [single,avg]

theorem orthogonal (p : Pool A) (x : V) (f : A → V) (h : p.avg f = 0) :
    p.avg (fun a => ‖x + f a‖^2) = ‖x‖^2 + p.avg (fun a => ‖f a‖^2) := by
  simp only [norm_add_sq_real,p.add,p.mul,p.right,h,inner_zero_right,mul_zero,p.const]
  ring

theorem centered (p : Pool A) (f : A → V) :
    p.avg (fun a => f a - p.avg f) = 0 := by rw [p.sub,p.const,sub_self]

theorem variance (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) = p.avg (fun a => ‖f a‖^2) - ‖p.avg f‖^2 := by
  have e := p.orthogonal (p.avg f) _ (p.centered f)
  simp only [add_sub_cancel] at e
  linarith

theorem variance_le (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) ≤ p.avg (fun a => ‖f a‖^2) := by
  rw [p.variance]
  exact sub_le_self _ (sq_nonneg _)

end Pool

def Batch (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Batch A n × A

def Pool.batch (p : Pool A) : (n : ℕ) → Pool (Batch A n)
  | 0 => Pool.single
  | n+1 => (p.batch n).pair p

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem draw_zero (p : Pool A) (f : Batch A 0 → W) :
    (p.batch 0).avg f = f () := Pool.avg_single f

theorem draw_succ (p : Pool A) (n : ℕ) (f : Batch A (n+1) → W) :
    (p.batch (n+1)).avg f =
      (p.batch n).avg (fun x => p.avg (fun a => f (x,a))) := Pool.avg_pair _ _ _

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
