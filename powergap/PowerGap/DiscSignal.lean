/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscOrders
public import PowerGap.CommutatorGrid

/-! On each good phase the real trace generating function is small. The zeroth moment is omitted. -/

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

def coeff (V : Rot E) (j : ℕ) := tau (op (V^(j+1)))
def signal (N : ℕ) (V : Rot E) (z : ℂ) := z*realPoly N (coeff V) z

theorem coeff_le (V : Rot E) (J : E →L[ℝ] E) (j : ℕ) :
    |coeff V j| ≤ ‖traces J V (j+1)‖ := by
  rw [coeff,traces,← map_pow op]
  exact Complex.abs_re_le_norm (ctau J (op (V^(j+1))))

theorem coeff_dom (r : ∀ i, A₀ 0 i = traces J V i) :
    dominated (coeff V) (fun j => A₀ 0 (j+1)) := by
  intro c n
  simp_rw [r,traces,← map_pow op]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp [coeff,Complex.re_sum,ctau]

theorem signal_control (r : ∀ i, A₀ 0 i = traces J V i) (f : Bounded A₀)
    (v : Both N A₀ true z) (d : ‖z‖^N ≤ tol) :
    ‖signal N V z‖ ≤ 1/40 := by
  have aux {u : ℂ} (w : Round N A₀ true u) (p : ‖u‖^N ≤ tol) :
      ‖u‖*‖poly N (fun j => A₀ 0 (j+1)) u‖ ≤ 1/80 := by
    rw [← norm_mul,← rowNext,endpoint]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow]
    refine (add_le_add (w 0 (by omega))
      ((mul_le_of_le_one_left (by positivity) (f 0 N)).trans p)).trans ?_
    norm_num [mixedTail,tol]
  rw [signal,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((coeff_dom r).bound N z) (norm_nonneg _)).trans ?_
  have d' := aux v.2 (by rw [Complex.norm_conj]; exact d)
  rw [Complex.norm_conj] at d'
  rw [mul_add]
  exact (add_le_add (aux v.1 d) d').trans (by norm_num)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
