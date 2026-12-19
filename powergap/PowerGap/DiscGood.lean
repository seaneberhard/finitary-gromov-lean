/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscSignal

/-! The radial bootstrap succeeds simultaneously on all phases outside an exceptional set of known weight. -/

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

theorem small_inside (p : 1 ≤ N) (r : ‖z‖ ≤ ρ) (d : (N:ℝ)^2*ρ^N ≤ tol) :
    (N:ℝ)^2*‖z‖^N ≤ tol ∧ ‖z‖^N ≤ tol := by
  have l : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r N)
    (sq_nonneg (N:ℝ))).trans d
  exact ⟨h,(le_mul_of_one_le_left (by positivity) (one_le_pow₀ l)).trans h⟩

theorem good_signal (p : 12 ≤ N) (f : Bounded A₀) (g : Bounded B₀)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : (N:ℝ)^2*ρ^N ≤ tol) (unit : ‖w‖ = 1)
    (reg : ∀ z, OnRadius w z → ordered N A₀ B₀ z) :
    ‖signal N V (ρ*w)‖ ≤ 1/40 := by
  have m : ‖(ρ:ℂ)*w‖ = ρ := by rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
  have u := (small_inside (by omega) m.le k).2
  refine signal_control r f (travel p f g a d e j (m ▸ u) unit ?_) u
  intro z hz s
  have t := (small_inside (by omega) s k).1
  exact ⟨(reg z hz).1 t,(reg z hz).2 t⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations
