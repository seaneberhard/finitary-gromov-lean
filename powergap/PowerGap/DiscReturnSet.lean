/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnTail
public import PowerGap.DiscReturnPoint
public import PowerGap.DiscReturnTrim

/-! A uniform charge estimate for the real part of the shorter polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


structure Quiet (N m h : ℕ) (ρ H : ℝ) : Prop where
  pos : 0 < m
  room : (h+1)*m < N
  extra : m+m < N
  half : 3*ρ^m + ρ^2 ≤ 1
  trim : N*ρ^m ≤ (1:ℝ)/10000
  tiny : (2*H+1)*(((m:ℝ)^2+1)*ρ^m) ≤ 1
  acc : ((m:ℝ)^2+1)*ρ^m ≤ 1/4
  wide : 10000*H ≤ (2:ℝ)^h

variable [Nontrivial E] {H c : ℝ}

theorem Quiet.pay (sc : Quiet N m h ρ H)
    (unit : ‖z‖ = ρ) (u : ‖z‖ ≤ 1) (nonneg : 0 ≤ c)
    (good : c ≤ 1 → ‖signal N V z‖ ≤ 1/40)
    (big : ‖signal N V z‖+1 ≤ H) :
    (signal m V z).re^2 ≤ 1/1000 + H*(signal m V z*(jump m V z)^h).re + H*(2*h+2)*c := by
  have r := sc.extra
  have small : ‖signal m V z‖ ≤ ‖signal N V z‖ + 1/10000 := by
    have l := signal_trim V (show m ≤ N by omega) u
    rw [unit] at l
    have y := norm_sub_norm_le (signal m V z) (signal N V z)
    rw [norm_sub_rev] at y
    linarith only [l,y,sc.trim]
  have fit : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [unit]; exact sc.half
  have g := jump_near V sc.pos u fit
  rw [unit] at g
  exact return_pay (by linarith only [small,big] : ‖signal m V z‖ ≤ H)
    sc.wide (mul_nonneg (by positivity) (pow_nonneg (unit ▸ norm_nonneg z) _))
    sc.tiny sc.acc (jump_unit V sc.pos fit) g nonneg fun x => by linarith only [small,good x]

theorem Quiet.energy (sc : Quiet N m h ρ H)
    (e : 0 ≤ ρ) (u : ρ ≤ 1) (p : 0 ≤ H)
    (cap : H*(2*h+2)*c ≤ (N:ℝ)/5000)
    (big : ∀ w : ℂ, ‖w‖ = 1 → ‖signal N V (ρ*w)‖ + 1 ≤ H)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N V (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400 := by
  have r := sc.extra
  have a (i : ℕ) (hi : i ∈ range N) :=
    let l := phase_norm (by omega : 0 < N) i
    let d : ‖(ρ:ℂ)*phase N i‖ = ρ := by rw [norm_mul,l,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    sc.pay d (d.le.trans u) (g i hi).1 (g i hi).2 (big _ l)
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel V ρ sc.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← mul_sum,j,mul_zero] at y
  rw [real_sum V ρ r]
  linarith only [y,(mul_le_mul_of_nonneg_left fee (show 0 ≤ H*(2*h+2) by positivity)).trans cap,
    Nat.cast_nonneg (α := ℝ) N]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
