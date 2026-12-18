/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarCluster

/-! The diameter price of the adjusted family already forces the starting trace interval. Apply the finite commutator construction to this letter. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {t i h : ℕ} {big : 600001 ≤ t}

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {s₀ : Finset I}

variable [DecidableEq (Rot E)] {q : ℕ}

theorem starting_letter (p : Ready big i h a R J K) :
    ∃ V ∈ relatives a R, StartingBias t J V := by
  let := Ready.nontrivial p
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^598799)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  have dp : 0 < finrank ℝ E := finrank_pos
  have d : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^300000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ p.dim
  obtain ⟨b,sub,j,hj,c,g⟩ := angle_cluster big p.dim dp d (s := a) (f := fun x => frame (op (R x)))
    (fun x _ => frame_unit (R x)) ne (fun x => op (R x)) ((weak big).ρ 0)
  by_contra! bad
  have v (x : I) (hx : x ∈ b) : 1 - bias J ((R j)⁻¹*R x) ≤ invPower t 610 := by
    have m : (R j)⁻¹*R x ∈ relatives a R :=
      mem_image.mpr ⟨(j,x),mem_product.mpr ⟨hj,sub hx⟩,rfl⟩
    have e := g x hx
    rw [frame_pair] at e
    exact le_of_not_gt fun hi => bad _ m ⟨e.trans (real_le_bias _ _),hi.le⟩
  have low := (p.bits.trans c).trans (Nat.mul_le_mul_left _
    (near_scalar_price big p.dim p.units (R j) v))
  rw [← pow_add] at low
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (scalar_price_loss big dp)).not_ge low

theorem Design.biased (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K) :
    ∃ W ∈ (relatives a R)^(t^244001*(q+1)), BiasedWord t (t^26600) J W := by
  obtain ⟨V,v,b⟩ := starting_letter p
  exact d.word p v b

end Sketch
end BGT.Gap.Power.Rotations
