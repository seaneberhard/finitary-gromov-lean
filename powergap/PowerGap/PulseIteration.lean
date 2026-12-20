/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinPropagation
public import PowerGap.DesignSteps

/-! Iterate the commutator while charging a factor of sixteen in length at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable [DecidableEq (Rot E)] {D : Finset (Rot E)}
  {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t j m : ℕ} {B ζ H : ℝ}

omit [FiniteDimensional ℝ E] in
theorem pulse_word (one : 1 ∈ D) (sym : D⁻¹ = D) (y : Y ∈ D^m) (u : U ∈ D^m) (v : V ∈ D^m) :
    pulse Y U V ∈ D^(16*m) := by
  have f {R : Rot E} (r : R ∈ D^m) : R⁻¹*Y*R ∈ D^(m+m+m) := by
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (word_inv sym r) y) r
  have l := mul_mem_mul (mul_mem_mul (mul_mem_mul (f u) (f v)) (word_inv sym (f u)))
    (word_inv sym (f v))
  rw [← pow_add,← pow_add,← pow_add] at l
  exact pow_subset_pow_right one (by omega) l

theorem PulseData.iterate (p : PulseData μ t Q J K B)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (a : 0 < ζ) (z : ζ ≤ H)
    (e : 8*(dR E)^6*(tower t 1164810)⁻¹ ≤ ζ^6)
    (j : ℕ) (step : ‖offset Y‖ ≤ 2^j*H)
    (small : ‖offset Y‖ ≤ 1/4) (low : ζ ≤ ‖offset Y‖)
    (w : ∀ r ∈ μ.atoms, r.2 ∈ D^m) (y : Y ∈ D^m) (c : StrongColumn J K Q B Y) :
    ∃ V ∈ D^(16^(j+1)*m), ζ^3 ≤ ‖offset V‖ ∧ ‖offset V‖ ≤ H ∧ StrongEntry J K Q B V := by
  induction j generalizing Y m with
  | zero =>
    obtain ⟨r,hr,s,hs,k,l,u⟩ := p.propagate (a.trans_le low) (by linarith only [small])
      (e.trans (pow_le_pow_left₀ a.le low 6)) c
    rw [pow_zero,one_mul] at step
    rw [pow_one]
    refine ⟨_,pulse_word one sym y (w r hr) (w s hs),(pow_le_pow_left₀ a.le low 3).trans k,
      l.trans ?_,u⟩
    nlinarith only [step,mul_le_mul_of_nonneg_right small (norm_nonneg (offset Y)),norm_nonneg (offset Y)]
  | succ j ih =>
    obtain ⟨r,hr,s,hs,k,l,u⟩ := p.propagate (a.trans_le low) (by linarith only [small])
      (e.trans (pow_le_pow_left₀ a.le low 6)) c
    have v := pulse_word one sym y (w r hr) (w s hs)
    by_cases h : ‖offset (pulse Y r.2 s.2)‖ ≤ H
    · have r₀ : 16*m ≤ 16^(j+1+1)*m :=
        Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) (by omega))
      exact ⟨_,pow_subset_pow_right one r₀ v,(pow_le_pow_left₀ a.le low 3).trans k,h,u⟩
    have dec : ‖offset (pulse Y r.2 s.2)‖ ≤ ‖offset Y‖/2 := by
      nlinarith only [l,mul_le_mul_of_nonneg_right small (norm_nonneg (offset Y))]
    rw [pow_succ,mul_assoc]
    refine ih (Y := pulse Y r.2 s.2) ?_ ?_ (z.trans (le_of_not_ge h)) ?_ v u.column
    · rw [pow_succ] at step
      linarith only [step,dec]
    · linarith only [small,dec]
    · exact fun r hr => pow_subset_pow_right one (by omega) (w r hr)

end Sketch
end BGT.Gap.Power.Rotations
