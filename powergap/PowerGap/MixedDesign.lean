/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedProduct
public import PowerGap.DesignSteps

/-! Implement the asymmetric moment estimate using the same finite design for each pair of input words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanMix (D : Finset (Rot E)) (J : E →L[ℝ] E) (q t l : ℕ) (ε : ℝ) : Prop :=
  ∀ (n m : ℕ) ⦃V W⦄, V ∈ D^n → W ∈ D^m → bias J V ≤ 1/100 → TwoTraces J W →
    ∃ Z ∈ D^(n+m+4*q), ‖ctau J (op Z) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧ Disc.AtLevel t l Z

omit [FiniteDimensional ℝ E] in
theorem word_mixed (sym : D⁻¹ = D) (v : V ∈ D^n) (w : W ∈ D^m) (u : U ∈ D^(2*q)) :
    V*U*W*U⁻¹ ∈ D^(n+m+4*q) := by
  rw [show n+m+4*q = n+2*q+m+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) w) (word_inv sym u)

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Design.can_mix (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanMix (relatives a R) J q t (powerLength t (finrank ℝ E)) (2*(power t τ)⁻¹) := by
  let := Ready.nontrivial p
  intro n m V W v w b e
  have x : Commute J (op V) := word_central p.left v
  have z : Commute J (op W) := word_central p.left w
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (norm_op W) x z
  have first : Meets 1 (2*(power t τ)⁻¹) (mixGrid J V W U) (flipGrid J V W U) := g
  have h := first.first (mix_start p.units b W U).1 (le_refl 1)
  rw [mix_row,traces_first,flip_col p.units c,traces_first,mixGrid,moments_base,pow_one] at h
  exact ⟨_,word_mixed (relatives_inv _ _) v w hu,h,f.mixed p.units c b e⟩

end Sketch
end BGT.Gap.Power.Rotations
