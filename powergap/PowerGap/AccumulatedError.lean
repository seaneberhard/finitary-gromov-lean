/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProductError

/-! The expected squared difference between a product and its centered linear part is at most a constant times the square of the accumulated single-step variance. -/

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

theorem iteration_room {m r : ℝ} (mp : 0 ≤ m) (small : 64*(m+1)*r ≤ 1) :
    (m+1+1+16*(m+1)*r)*(1000*m^2*r^2) +
      ((m+1)^2*16*r^2+(m+1)*64*r^2) + 16*(m+1)*r*(4*m*(4*r)) ≤
    (m+1)*(1000*(m+1)^2*r^2) := by
  have b : 0 ≤ 478*m^2+2648*m+920 := by positivity
  have c := mul_nonneg b (sq_nonneg r)
  have d := mul_le_mul_of_nonneg_right small (show 0 ≤ 250*m^2*r^2 by positivity)
  linarith only [c,d]

omit [FiniteDimensional ℝ V] in
theorem LocalError.total (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    (n : ℕ) (small : 64*(n:ℝ)*r ≤ 1) :
    (p.batch n).avg (fun z => ‖discrepancy f u D x n z‖^2) ≤ 1000*n^2*r^2 := by
  induction n with
  | zero => simp [draw_zero,discrepancy,product,h.start,acc]
  | succ n ih =>
    rw [Nat.cast_succ] at small
    have kp : 0 < (n:ℝ)+1 := by positivity
    have b := ih ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (show (0:ℝ) ≤ 64 by norm_num)) hr).trans small)
    have e := m.second_le x n
    have g := e.trans (mul_le_mul_of_nonneg_left h.size (by positivity))
    rw [draw_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ kp
    rw [← Pool.mul]
    refine ((p.batch n).mono (fun z _ => h.step hr n z kp.le)).trans ?_
    rw [Pool.add,Pool.add,Pool.mul,Pool.const,Pool.mul]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left b (by positivity)) le_rfl)
      (mul_le_mul_of_nonneg_left g (by positivity))).trans
        (iteration_room (Nat.cast_nonneg _) small)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
