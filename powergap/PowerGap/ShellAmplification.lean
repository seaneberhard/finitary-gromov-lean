/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleWords

/-! A small coarse net for a word ball bounds the number of separated rotations in every fine shell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}

def multiplicity (b : ℕ) := 3*(100000000*b)^16000001

theorem inside_shell (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (mix : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 → StepMix law r (R i)) (fine : ρ^2 ≤ r)
    (n₀ : 0 < n) (small : 1000000*(n:ℝ)*r ≤ 1)
    (slack : 1000000*(n:ℝ)*r^2 ≤ ρ^2) (room : 1000000*ε^2 ≤ n*ρ^2)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c)
    (letters : ∀ i ∈ s, R i ∈ D) (ball : ∀ i ∈ s, separation (R i) 1 ≤ 2*ρ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)) :
    s.card < multiplicity c.card := by
  have a : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 := by
    intro i hi
    refine (pow_le_pow_left₀ (norm_nonneg _) (ball _ hi) 2).trans ?_
    exact le_of_eq (by ring)
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast n₀
  have nr : 0 ≤ r := (sq_nonneg ρ).trans fine
  have a' (i : I) (hi : i ∈ s) : ‖vector (R i)‖^2 ≤ 4*r :=
    (a i hi).trans (mul_le_mul_of_nonneg_left fine (by norm_num))
  have e : 2048*ρ^2 ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_right u nr,fine,nr]
  have v : 16*r^2 ≤ ρ^2/128 := by
    linarith only [slack,mul_le_mul_of_nonneg_right u (sq_nonneg r),sq_nonneg r]
  obtain ⟨f,hf⟩ := record_net one sym short letters space net
  have w : Records (sample law) action (fun i => vector (R i)) (readout f R n)
      vector (ρ^2) c s := by
    refine ⟨action_iso law,by positivity,e,n₀,a,fun i hi => ((mix i hi (a i hi)).drift (a' _ hi)).trans v,?_,?_,
      fun b hb i hi => (hf b hb i hi).1⟩
    · intro i hi j hj ne
      rw [vector_sub]
      exact pow_lt_pow_left₀ (sep _ hi _ hj ne) hr.le (by decide)
    intro i hi
    exact ((mix i hi (a i hi)).localError (a' i hi)).fit (action_iso law).center nr
      small slack room (fun b hb => (hf b hb i hi).2)
  exact w.count (net.nonempty ⟨1,one_mem_pow one⟩)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
