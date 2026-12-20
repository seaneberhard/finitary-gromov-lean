/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcSpan

/-! A single short-word ball includes all the translated comparisons, also for powers of the orbit seed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem arc_include (big : 6000001 ≤ t) (one : 1 ∈ D) (le : n ≤ L*t^3000004)
    (p : U ∈ D^n) : U ∈ D^arcReach t L :=
  pow_subset_pow_right one (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < t) (by decide : 3000004 ≤ 3000006)))) p

omit [FiniteDimensional ℝ E] in
theorem arc_diff (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (le : n ≤ 32*L)
    (p : U ∈ D^n) (v : V ∈ D^n) : U⁻¹*V ∈ D^arcReach t L := by
  have a := mul_mem_mul (word_inv sym p) v
  rw [← pow_add] at a
  have u : 64 ≤ t^3000004 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  exact arc_include big one (le_trans (by omega : n+n ≤ 64*L)
    ((mul_comm _ _).le.trans (Nat.mul_le_mul_left _ u))) a

omit [FiniteDimensional ℝ E] in
theorem arc_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^n) (v : V ∈ D^n) (w : W ∈ D^m)
    (ln : n ≤ 32*L) (lm : m ≤ L*t^3000002) :
    W⁻¹*(U⁻¹*V)*W ∈ D^arcReach t L := by
  have a := mul_mem_mul (mul_mem_mul (word_inv sym w) (mul_mem_mul (word_inv sym p) v)) w
  rw [← pow_add,← pow_add,← pow_add] at a
  have h : 64 ≤ t^3000002 := le_trans (by omega : 64 ≤ t) (Nat.le_self_pow (by decide) _)
  have u := Nat.mul_le_mul_left L h
  have s := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 3000002 < 3000003) (by decide : 3000002 < 3000003))
  have r := Nat.mul_le_mul_left L (power_add (by omega : 2 ≤ t)
    (by decide : 3000002 < 3000004) (by decide : 3000003 < 3000004))
  rw [mul_add] at s r
  exact arc_include big one (by omega) a

omit [FiniteDimensional ℝ E] in
theorem arc_power_twist (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (p : U ∈ D^L) (v : V ∈ D^L) (w : W ∈ D^L) (lt : j < t^3000001) :
    ((turn W U)^j)⁻¹ * ((turn W U)⁻¹ * turn W V) * (turn W U)^j ∈ D^arcReach t L := by
  have r := turn_word sym w p
  have a := pow_mem_pow (n := j) r
  rw [← pow_mul] at a
  refine arc_twist big one sym r (turn_word sym w v) a (by omega) ?_
  rw [show (L+L+L)*j = L*(3*j) by ring,pow_succ' t 3000001]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) lt.le)

end Sketch
end BGT.Gap.Power.Rotations
