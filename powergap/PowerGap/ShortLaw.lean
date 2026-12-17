/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Averaging

/-! Normalize the weighted packing. A single law compares all nonnegative tests and is supported on words of explicitly bounded length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Law (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  atoms : Finset (Mark E)
  mass : Mark E → ℝ
  pos : ∀ x ∈ atoms, 0 ≤ mass x
  total : ∑ x ∈ atoms, mass x = 1

def Law.mean {V : Type} [AddCommMonoid V] [Module ℝ V] (law : Law E) (F : Rot E → V) : V :=
  ∑ x ∈ law.atoms, law.mass x • F x.2

def Law.Compares (law : Law E) (A : Finset (Rot E)) (ρ ε β : ℝ) : Prop :=
  ∀ X ∈ A, ∀ (F G : Rot E → ℝ) (B : ℝ),
    (∀ U, 0 ≤ F U) → (∀ U, F U ≤ B) → (∀ U, 0 ≤ G U) →
    (∀ U V, ‖op U-op V‖ ≤ ρ → F U ≤ G V) →
    law.mean (fun U => F (X*U)) ≤ (1+ε)*law.mean G + β*B

variable [DecidableEq (Rot E)]

def Law.Short (law : Law E) (A : Finset (Rot E)) (q : ℕ) : Prop :=
  law.atoms ⊆ marks A q

theorem average_words (A : Finset (Rot E)) {q K : ℕ} {ε ρ β : ℝ}
    (qp : 0 < q) (p : 0 < ε) (rp : 0 ≤ ρ) (bp : 0 ≤ β)
    (fit : ε*K ≤ β*((1+ε)^q-1))
    (box : ∀ s : Finset (Mark E), Apart s mdist ρ → s.card ≤ K) :
    ∃ law : Law E, law.Short A q ∧ law.Compares A ρ ε β := by
  obtain ⟨s,h⟩ := optimal_exists (marks A q) mdist ρ (weight q ε)
  let W := ∑ i ∈ s, weight q ε i
  have Wp : 0 < W := (sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < 1+ε)
    qp.ne')).trans_le (initial_weight h)
  let law : Law E := ⟨s,fun i => W⁻¹ * weight q ε i,
    fun i _ => mul_nonneg (by positivity) (weight_nonneg p.le i),by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ Wp.ne'⟩
  have mean (F : Rot E → ℝ) :
      law.mean F = W⁻¹ * ∑ i ∈ s, weight q ε i * F i.2 := by
    simp only [Law.mean,law,smul_eq_mul,mul_assoc,Finset.mul_sum]
  refine ⟨law,h.sub,?_⟩
  intro X hx F G B fp b gp test
  have le := weighted_comparison h p.le rp hx fp b gp test
  have ns : (s.card:ℝ) ≤ K := by exact_mod_cast box _ h.far
  have err : ε*s.card ≤ β*W :=
    (mul_le_mul_of_nonneg_left ns p.le).trans
      (fit.trans (mul_le_mul_of_nonneg_left (initial_weight h) bp))
  have hB := (fp 1).trans (b _)
  rw [mean,mean]
  apply (mul_le_mul_iff_right₀ Wp).mp
  rw [← mul_assoc,mul_inv_cancel₀ Wp.ne',one_mul,mul_add,
    mul_left_comm W (1+ε),← mul_assoc W W⁻¹,mul_inv_cancel₀ Wp.ne',one_mul,
    ← mul_assoc W β,mul_comm W β]
  exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right err hB))

end BGT.Gap.Power.Rotations
