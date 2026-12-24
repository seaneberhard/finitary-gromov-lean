/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DensityArc
public import PowerGap.ArcSample
public import PowerGap.OrbitRestart

/-! Restart via a translate packing on the phase-labelled mesh. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem observed_restart {s₁ : ℕ} {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c)
    (reserve : WindowReserve (relatives S R) t q j s₁) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^(1512209+s₁))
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
  obtain ⟨s,ss,ap,more⟩ := reserve
  have gap : 4*invPower t 200 ≤ invPower t 100 := invPower_gain big (by decide) (by norm_num)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (arc_fine big) gap ?_
    intro y hy X hx
    obtain ⟨Y,hy,c,_⟩ := o.net (y*X) (by
      refine pow_subset_pow_right (Ready.has_one p)
        (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
      rw [pow_add]
      exact mul_mem_mul (ss hy) (o.words (sub (sf hx))))
    exact ⟨Y,hy,c⟩
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations
