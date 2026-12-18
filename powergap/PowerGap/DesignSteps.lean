/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommutatorStep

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

set_option exponentiation.threshold 1200000
variable {t i h q n : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanSquare (D : Finset (Rot E)) (J : E →L[ℝ] E) (q L : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) ⦃V⦄, V ∈ D^n → ∃ W ∈ D^(2*n+4*q), SquaresBias L ε J V W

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
theorem sample_error (big : 600001 ≤ t) : 2*(power t 1)⁻¹ ≤ 1/1000 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
  linarith only [power_big big 1 (by decide)]

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Ready.has_one (p : Ready big i h a R J K) : 1 ∈ relatives a R := by
  obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^543999)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  exact mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩

theorem Ready.nontrivial (p : Ready big i h a R J K) : Nontrivial E :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le p.rank)

theorem Design.commutator (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    (v : V ∈ (relatives a R)^n) :
    ∃ U ∈ (relatives a R)^(2*q), SquaresBias (t^70300) (2*(power t 29050)⁻¹) J V ⁅V,U⁆ := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,⟨u,_⟩,g,f,r⟩ := d.good_sample p (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _)
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have c : Commute J (op U) := u
  have z := commute_adj x j
  have l : 2 ≤ t^70300 := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) _)
  have tail := commutator_step p.units c l (sample_error big)
    (f.meets p.units x (commute_spun c j z)) (reversed_equations p.units x z c r)
  have h := commutator_first p.units c (le_refl 1) (g.meets p.units x (commute_spun c j z))
  exact ⟨U,hu,h,tail.second,tail.tail⟩

theorem Design.can_square (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K) :
    CanSquare (relatives a R) J q (t^70300) (2*(power t 29050)⁻¹) := by
  intro n V v
  obtain ⟨U,hu,u⟩ := d.commutator p v
  exact ⟨_,word_commutator (relatives_inv _ _) v hu,u⟩

end Sketch
end BGT.Gap.Power.Rotations
