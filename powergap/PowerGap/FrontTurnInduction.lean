/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnScale

/-! Iterating two adjacent commutators and propagating the last bound backwards. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


theorem turn_induction (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (u : BallWord D L₁ n δ b X) (v : BallWord D L₁ n δ b Y)
    (x : ‖offset X‖ ≤ a/2) (y : ‖offset Y‖ ≤ a/2) (ash : a ≤ 1)
    (e : a^(2^k) ≤ δ) (len : 16^k*n ≤ L₁)
    (C : ℝ) (h : 2*dR E ≤ C) (p : 1 ≤ C) :
    (‖offset (turnComm X Y)‖/C)^(4^k) ≤ 16^k*b := by
  have cp : 0 < C := by linarith only [p]
  induction k generalizing n a b X Y with
  | zero =>
    rw [pow_zero,one_mul] at len
    rw [pow_zero,pow_one] at e
    rw [pow_zero,pow_one,pow_zero,one_mul]
    refine (div_le_self (norm_nonneg _) p).trans ?_
    rw [turn_norm,error_reversed]
    exact v.bound _ (pow_subset_pow_right o len u.mem)
      (by linarith only [x,e,norm_nonneg (offset X)])
  | succ k ih =>
    have ap : 0 ≤ a := by linarith only [x,norm_nonneg (offset X)]
    have sq := pow_le_of_le_one ap ash (by decide : 2 ≠ 0)
    have f := u.turn v sym
    have g := (v.relax o le_rfl (by omega : n ≤ 4*n) (by linarith only [bp] : b ≤ 4*b)).turn f sym
    have i := turn_scale x y
    have j := turn_scale y (i.trans (by linarith only [sq] : a^2/2 ≤ a/2))
    rw [show 4*(4*n) = 16*n by omega,show 4*(4*b) = 16*b by ring] at g
    rw [pow_succ' 2,pow_mul] at e
    rw [pow_succ 16,mul_assoc] at len
    have t := ih (by positivity : 0 ≤ 16*b)
      (f.relax o le_rfl (by omega) (by linarith only [bp])) g i j (sq.trans ash) e len
    rw [pow_succ' 4,pow_mul,pow_succ (16:ℝ),mul_assoc]
    exact (pow_le_pow_left₀ (by positivity) (turn_recover (x.trans (by linarith only [ash]))
      (y.trans (by linarith only [ash])) C h p) _).trans t

end Front
end BGT.Gap.Power.Rotations
