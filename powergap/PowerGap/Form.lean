/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Point
public import GrowthGap.WalkMetric

/-! Quadratic tests for a positive contraction and an arbitrary shift.
The trace controls the rank contribution. No dimension factor is paid
when the center of the form changes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Form (ι : Type) [Fintype ι] where
  A : Matrix ι ι ℝ
  sym : Aᵀ = A
  contract : ∀ v, len (A *ᵥ v)^2 ≤ v ⬝ᵥ A *ᵥ v

namespace Form
variable (P : Form ι)

def energy (x : ι → ℝ) := x ⬝ᵥ P.A *ᵥ x

omit [DecidableEq ι] in
theorem nonneg (x : ι → ℝ) : 0 ≤ P.energy x :=
  (sq_nonneg _).trans (P.contract x)

omit [DecidableEq ι] in
theorem prod (x y : ι → ℝ) : x ⬝ᵥ P.A *ᵥ y = y ⬝ᵥ P.A *ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,P.sym,dotProduct_comm]

omit [DecidableEq ι] in
theorem cont (b : ι → ℝ) : Continuous (fun x => P.energy (x+b)) := by
  simp only [energy,mulVec,dotProduct,Pi.add_apply]
  fun_prop

theorem component (x b : ι → ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun r => (P.A *ᵥ (line x i r+b)) j) (P.A j i) t := by
  simp only [Matrix.mulVec,dotProduct_add]
  exact (Potential.dot_deriv x (P.A j) i t).add_const _

theorem deriv (x b : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun r => P.energy (line x i r+b)) (2*(P.A *ᵥ (line x i t+b)) i) t := by
  let y := line x i t+b
  let z := P.A *ᵥ y
  have h := HasDerivAt.fun_sum (u := (univ : Finset ι))
    (fun j _ => ((line_deriv x i j t).add_const (b j)).mul (P.component x b i j t))
  apply h.congr_deriv
  change (∑ j, ((Pi.single i 1 : ι → ℝ) j * z j + y j * P.A j i)) = 2*z i
  rw [sum_add_distrib]
  change (Pi.single i 1 : ι → ℝ) ⬝ᵥ z + (y ᵥ* P.A) i = _
  rw [single_dotProduct,one_mul,← mulVec_transpose,P.sym,two_mul]

def shifted (b : ι → ℝ) : Potential ι where
  f x := P.energy (x+b)
  d x i := 2*(P.A *ᵥ (x+b)) i
  dd _ i := 2*P.A i i
  nonneg _ := P.nonneg _
  cont := P.cont b
  first := fun x i t => P.deriv x b i t
  second := fun x i t => (P.component x b i i t).const_mul _

theorem op_shifted (x b : ι → ℝ) :
    (P.shifted b).op x = 2*P.A.trace - 2*P.energy (x+b) + 2*(b ⬝ᵥ P.A *ᵥ (x+b)) := by
  simp only [Potential.op,shifted,energy,add_dotProduct]
  simp only [Matrix.trace,Matrix.diag_apply,
    dotProduct,mul_sum,sum_sub_distrib]
  rw [show (∑ i, x i * (2 * (P.A *ᵥ (x + b)) i)) =
    ∑ i, 2 * (x i * (P.A *ᵥ (x + b)) i) from sum_congr rfl (fun _ _ => by ring)]
  simp only [← mul_sum]
  ring

theorem spread {M : ℝ} {k : ℕ} (b : ι → ℝ) (hi : 2*k + 4 ≤ P.A.trace)
    (size : 2 + len b^2 ≤ M) : (P.shifted b).Spread k M := by
  constructor
  · intro x
    have g := P.contract (x+b)
    rw [← dot_self] at g
    simp only [shifted]
    calc
      _ = 4*((P.A *ᵥ (x+b)) ⬝ᵥ (P.A *ᵥ (x+b))) := by
        rw [dotProduct,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g (by norm_num)
  intro x
  let y := x+b
  let w := P.A *ᵥ y
  have h : (b ⬝ᵥ w)^2 ≤ (M-2)*P.energy y := by
    have t := pow_le_pow_left₀ (abs_nonneg _) (dot_le b w) 2
    rw [sq_abs,mul_pow] at t
    exact t.trans (mul_le_mul (by linarith) (P.contract y) (sq_nonneg _) (by nlinarith))
  rw [P.op_shifted]
  change 4*((k:ℝ)+1)+2-M*P.energy y ≤ 2*P.A.trace - 2*P.energy y + 2*(b ⬝ᵥ w)
  linarith only [h,hi,sq_nonneg ((b ⬝ᵥ w)+1)]

end Form

end BGT.Gap.Power.Test
