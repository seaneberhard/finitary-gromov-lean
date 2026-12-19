/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramControl
public import PowerGap.GramFrame

/-! A contraction across a row and a column pays only one squared operator norm. -/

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

def thread (A : Type) (M : D → D → ℝ) :
    (D × A → ℝ) →ₗ[ℝ] D × A → ℝ where
  toFun v x := ∑ j, M x.1 j * v (j,x.2)
  map_add' := by intro v w; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by intro s v; ext; simp [mul_sum,mul_left_comm]

theorem thread_energy (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j * x j) ≤ r*energy x) (x : D × A → ℝ) :
    energy (thread A M x) ≤ r*energy x := by
  rw [energy,energy,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset A)) (f := fun i a => x (i,a)^2),
    mul_sum]
  exact sum_le_sum fun a _ => cost (fun j => x (j,a))

theorem mass_change (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) :
    mass (L ∘ T) ≤ r^2 * mass T := by
  simpa using frame_bound (Y := fun _ : Unit => C) (fun _ => L) rp
    (fun x => by simpa using k x) T

theorem cross_cost (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : B → D × A → ℝ) (U : C → D × A → ℝ) :
    2 * area (pair (thread A M ∘ T) U) ≤ r*(mass T + mass U) := by
  apply le_of_mul_le_mul_left _ p
  have a := gram_amgm (thread A M ∘ T) U r
  have b := mass_change (thread A M) p.le (thread_energy M cost) T
  linarith only [a,b]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
