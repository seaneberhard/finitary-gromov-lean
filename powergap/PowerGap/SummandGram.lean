/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleSums

/-! Sum the squares of the entries of a Gram matrix in either order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {I B₀ : Type}

def gramMass (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, ‖∑ k ∈ T, f i k * conj (f j k)‖^2

theorem gramComplex (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :
    (gramMass S T f : ℂ) =
      ∑ p ∈ S ×ˢ S, ∑ q ∈ T ×ˢ T,
        (f p.1 q.1 * conj (f p.2 q.1)) * (conj (f p.1 q.2) * f p.2 q.2) := by
  simp only [gramMass,Complex.ofReal_sum,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum]
  simp only [map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  exact sum_comm

theorem gramSwap (S : Finset I) (T : Finset B₀) (f : I → B₀ → ℂ) :
    gramMass S T f = gramMass T S (fun k i => f i k) := by
  apply Complex.ofReal_injective
  rw [gramComplex,gramComplex,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
