/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadTight

/-! Uniform contraction through a restart with fixed probability. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

def startLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Law E where
  atoms := {(0,1)}
  mass := fun _ => 1
  pos := fun _ _ => by norm_num
  total := by simp

theorem start_short : (startLaw E).Short H 0 := by
  intro i hi
  have a : i = (0,1) := mem_singleton.mp hi
  subst i
  rw [mem_marks]
  simp

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem SpreadData.fall (r : SpreadData law μ H P δ θ)
    (u : U ∈ H) (w : W ∈ H) (pair : RecordedPair P U W δ)
    (rate : 2*‖frame (twin U W)‖^2+2*δ ≤ a)
    (cap : ∀ y, beam ν (twin U W) y ≤ a*‖y‖^2) (nx : ‖x‖ = 1) :
    beam (restarted μ ν r.tp.le (r.ts.trans (by norm_num))) (twin U W) x ≤
      θ*δ + (1-θ)*a := by
  rw [beam_update]
  have nb : ‖twin U W‖ ≤ 1 := step_bound _
  have pos : 0 ≤ 1-θ := by linarith only [r.ts]
  by_cases h : a - 2*θ ≤ smoothBeam μ ν (twin U W) x
  · have xx := r.peak nb rate cap nx (by linarith only [h,r.tp])
    have ux := r.peak_at nb rate cap nx h u
    have wx := r.peak_at nb rate cap nx h w
    refine add_le_add (mul_le_mul_of_nonneg_left
      (twin_small r.dp.le r.ds pair nx xx ux wx) r.tp.le) (mul_le_mul_of_nonneg_left ?_ pos)
    apply Law.mean_le
    intro V
    simpa only [LinearIsometryEquiv.norm_map,nx,one_pow,mul_one] using cap (V⁻¹ x)
  have m := (spread_contraction nb x).trans nx.le
  have z := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) m (n := 2)) r.tp.le
  have p := mul_le_mul_of_nonneg_left (le_of_not_ge h) pos
  linarith only [z,p,mul_le_mul_of_nonneg_left r.ts r.tp.le,mul_nonneg r.tp.le r.dp.le]

def spreadRate (B : E →L[ℝ] E) (δ θ : ℝ) (i : ℕ) :=
  2*‖frame B‖^2+2*δ+(1-θ)^i

theorem SpreadData.iterate (r : SpreadData law μ H P δ θ)
    (one : 1 ∈ H) (short : μ.Short H q) (i : ℕ) :
    ∃ ν : Law E, ν.Short H (i*(q+1)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W δ → ∀ x, beam ν (twin U W) x ≤ spreadRate (twin U W) δ θ i * ‖x‖^2 := by
  have ps : 0 ≤ 1-θ := by linarith only [r.ts]
  induction i with
  | zero =>
    rw [zero_mul]
    refine ⟨startLaw E,start_short,?_⟩
    intro U _ W _ _
    apply beam_cap
    intro x nx
    have nb : ‖twin U W‖ ≤ 1 := step_bound _
    refine (le_abs_self _).trans ((beam_unit _ nb nx.le).trans ?_)
    unfold spreadRate
    rw [pow_zero]
    linarith only [r.dp,sq_nonneg ‖frame (twin U W)‖]
  | succ i ih =>
    obtain ⟨ν,t,c⟩ := ih
    rw [Nat.succ_mul,show i*(q+1)+(q+1) = q+i*(q+1)+1 by omega]
    refine ⟨_,restarted_short one r.tp.le (r.ts.trans (by norm_num)) short t,?_⟩
    intro U u W w pair
    apply beam_cap
    intro x nx
    have a := c U u W w pair
    refine (r.fall u w pair (by unfold spreadRate; exact le_add_of_nonneg_right (pow_nonneg ps i)) a nx).trans ?_
    unfold spreadRate
    rw [pow_succ' (1-θ) i]
    linarith only [mul_nonneg r.tp.le (sq_nonneg ‖frame (twin U W)‖),mul_nonneg r.tp.le r.dp.le]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations
