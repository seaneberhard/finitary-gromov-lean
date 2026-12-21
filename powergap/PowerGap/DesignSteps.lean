/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommutatorStep
public import PowerGap.ScreenDesign

/-! The word length of one step is twice the input length plus four times the design length parameter. No simultaneous choice across different words is required. -/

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

def CanSquare (D : Finset (Rot E)) (J : E →L[ℝ] E) (q t l : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) ⦃V⦄, V ∈ D^n → ∃ W ∈ D^(2*n+4*q), SquaresBias (t^l) ε J V W ∧ (TwoTraces J V → Disc.AtLevel t l W)

omit [FiniteDimensional ℝ E] in
theorem word_inv (sym : D⁻¹ = D) (v : V ∈ D^n) : V⁻¹ ∈ D^n := by
  have p : V⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨V,v,rfl⟩
  rwa [← inv_pow,sym] at p

omit [FiniteDimensional ℝ E] in
theorem word_commutator (sym : D⁻¹ = D) (v : V ∈ D^n) (u : U ∈ D^(2*q)) :
    ⁅V,U⁆ ∈ D^(2*n+4*q) := by
  rw [commutatorElement_def,show 2*n+4*q = n+2*q+n+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) (word_inv sym v)) (word_inv sym u)

omit [FiniteDimensional ℝ E] in
theorem sample_error (big : 6000001 ≤ t) : 2*(power t 1)⁻¹ ≤ 1/1000 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
  linarith only [power_big big 1 (by decide)]

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Ready.has_one (p : Ready big i h a R J K) : 1 ∈ relatives a R := by
  obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3239994)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  exact mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩

theorem Ready.nontrivial (p : Ready big i h a R J K) : Nontrivial E :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le p.rank)

theorem Design.commutator (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (v : V ∈ (relatives a R)^n) :
    ∃ U ∈ (relatives a R)^(2*q), SquaresBias (t^(powerLength t (finrank ℝ E))) (2*(power t τ)⁻¹) J V ⁅V,U⁆ ∧
      (TwoTraces J V → Disc.AtLevel t (powerLength t (finrank ℝ E)) ⁅V,U⁆) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) x z
  have l : 2 ≤ t^(Disc.prefixDegree (powerLength t (finrank ℝ E))) := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by unfold Disc.prefixDegree; omega) _)
  have tail := local_commutator_step p.units c l (sample_error big) f.early f.reverse
  have h := commutator_first p.units c (le_refl 1) g
  exact ⟨U,hu,⟨h,tail.second,fun v => (f.commutator p.units c v).1⟩,f.commutator p.units c⟩

theorem Design.can_square (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanSquare (relatives a R) J q t (powerLength t (finrank ℝ E)) (2*(power t τ)⁻¹) := by
  intro n V v
  obtain ⟨U,hu,u⟩ := d.commutator p cut ok v
  exact ⟨_,word_commutator (relatives_inv _ _) v hu,u⟩

end Sketch
end BGT.Gap.Power.Rotations
