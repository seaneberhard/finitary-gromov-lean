/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscEnergy

/-! An explicit exceptional mass bound closes the second moment estimate, without passing to infinite series. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {A₀ B₀ : MomentGrid}

theorem total_energy {H c : ℝ} (p : 12 ≤ N) (f : Bounded A₀) (g : Bounded B₀)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : (N:ℝ)^2*ρ^N ≤ tol)
    (q : Charge N c (ordered N A₀ B₀))
    (u : ∀ w : ℂ, ‖w‖ = 1 → ‖signal N V (ρ*w)‖ ≤ H)
    (b : H^2*c ≤ (N:ℝ)/1000) :
    ∑ i ∈ range N, ‖signal N V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400 := by
  obtain ⟨A,fee,ok⟩ := q
  have t (i : ℕ) (hi : i ∈ range N) :
      ‖signal N V (ρ*phase N i)‖^2 ≤ (1/40:ℝ)^2 + H^2*A i := by
    obtain ⟨l,v⟩ := ok i hi
    have w := phase_norm (by omega : 0 < N) i
    rcases le_total (A i) 1 with h|h
    · exact (pow_le_pow_left₀ (norm_nonneg _) (good_signal p f g a d r e j k w (v h)) 2).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_left₀ (norm_nonneg _) (u _ w) 2).trans
      ((le_mul_of_one_le_right (sq_nonneg _) h).trans (le_add_of_nonneg_left (sq_nonneg _)))
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith only [(mul_le_mul_of_nonneg_left fee (sq_nonneg H)).trans b,Nat.cast_nonneg (α := ℝ) N]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
