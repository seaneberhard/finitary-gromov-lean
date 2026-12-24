/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GraphCluster

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem new_start {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^1512209)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 3000001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (last_room big (t^32)) gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations
