/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenPair
public import PowerGap.RowRoom

/-! Pair the rank error with the four neighboring moment entries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def loopPrice (A B : MomentGrid) (ε : ℝ) (m i j : ℕ) :=
  ‖A 0 i‖ + ‖A m (j+1)‖ + ε + (‖B 1 i‖ + ‖A (m+1) j‖ + ε)

theorem screen_cost (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m i j : ℕ) (l : Fin 4) :
    |loopTerm (units4 J K l) (adjoint (units4 J K w)*X^(m+1)) X Y i j -
      loopTerm (screen P (units4 J K) l) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y i j| ≤
      2*ε*loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i j := by
  have a (k : ℕ) : Commute J (altWord X Y k) := cy.mul_right ((cx.mul_right cy).pow_right _)
  have b := screen_pair s p t ep (pow_small x (m+1)) (pow_small (mul_small y x) i)
    (alt_small x y j) (cx.pow_right _) ((cy.mul_right cx).pow_right _) (a j) lo l
  have c := screen_pair s p t ep (pow_small x (m+1)) (alt_small x y i) (pow_small (mul_small x y) j)
    (cx.pow_right _) (a i) ((cx.mul_right cy).pow_right _) lo l
  have e : X^(m+1)*altWord X Y j = X^m*(X*Y)^(j+1) := by
    rw [pow_succ X,mul_assoc,alt_power]
  rw [ctau_swap s cx,e] at b
  rw [ctau_alt s cy] at c
  simp only [loopTerm,loopPrice,momentsOf,pow_zero,one_mul,pow_one]
  rw [sub_sub_sub_comm,mul_add (2*ε) (_ + _ + ε)]
  exact (abs_sub _ _).trans (add_le_add b c)

theorem screen_loop (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m k : ℕ) :
    |loopSum (units4 J K) (adjoint (units4 J K w)*X^(m+1)) X Y k -
      loopSum (screen P (units4 J K)) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y k| ≤
      8*ε*∑ i ∈ range (k+1), loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i (k-i) := by
  rw [loopSum,loopSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
    screen_cost s p t ep x y cx cy lo m i (k-i) l).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Sketch
end BGT.Gap.Power.Rotations
