/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBound

/-! A local drift and a local mean-square bound suffice for a linear approximation to a product of independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def product (u : A → G) : (n : ℕ) → Batch A n → G
  | 0, _ => 1
  | n+1, z => product u n z.1 * u z.2

def increment (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V) (g : G) (a : A) :=
  f (g*u a) - f g - D a x

structure LocalError (p : Pool A) (D : A → V →L[ℝ] V) (x : V)
    (f : G → V) (u : A → G) (r : ℝ) : Prop where
  start : f 1 = 0
  size : ‖x‖^2 ≤ 4*r
  drift : ∀ g, ‖p.avg (increment f u D x g)‖^2 ≤ 16*r^2
  noise : ∀ g, p.avg (fun a => ‖increment f u D x g a‖^2) ≤ 8*r*‖f g‖^2 + 64*r^2

def discrepancy (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) := f (product u n z) - acc D n z x

omit [FiniteDimensional ℝ V] in
theorem discrepancy_step (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) (a : A) :
    discrepancy f u D x (n+1) (z,a) =
      discrepancy f u D x n z + increment f u D x (product u n z) a := by
  simp only [discrepancy,product,acc,add_apply,increment]
  abel

omit [FiniteDimensional ℝ V] in
theorem expand_error (p : Pool A) (v : V) (e : A → V) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖v+e a‖^2) ≤
      (m+1)*‖v‖^2 + m^2*‖p.avg e‖^2 + m*p.avg (fun a => ‖e a‖^2) := by
  have t := twice_dot v (m • p.avg e)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg mp,mul_pow] at t
  simp only [norm_add_sq_real,p.add,p.const,p.mul,p.right]
  linarith only [t]

omit [FiniteDimensional ℝ V] in
theorem LocalError.step (h : LocalError p D x f u r) (hr : 0 ≤ r)
    (n : ℕ) (z : Batch A n) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖discrepancy f u D x (n+1) (z,a)‖^2) ≤
      (m+1+16*m*r)*‖discrepancy f u D x n z‖^2 +
      (m^2*16*r^2 + m*64*r^2) + 16*m*r*‖acc D n z x‖^2 := by
  simp only [discrepancy_step]
  have e : ‖f (product u n z)‖^2 ≤
      2*‖discrepancy f u D x n z‖^2 + 2*‖acc D n z x‖^2 := by
    let y := discrepancy f u D x n z
    have a := twice_dot y (acc D n z x)
    have b := norm_add_sq_real y (acc D n z x)
    rw [show y + acc D n z x = f (product u n z) by simp [y,discrepancy]] at b
    linarith only [a,b]
  refine (expand_error p _ _ mp).trans ?_
  have z₁ := mul_le_mul_of_nonneg_left (h.drift (product u n z)) (sq_nonneg m)
  have z₂ := mul_le_mul_of_nonneg_left (h.noise (product u n z)) mp
  have z₃ := mul_le_mul_of_nonneg_left e (show 0 ≤ 8*m*r by positivity)
  linarith only [z₁,z₂,z₃]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
