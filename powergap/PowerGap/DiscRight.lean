/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscLeft

/-! Transfer the row bounds to the second factors, including the shift by one degree. -/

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

variable {l w₀ : Fin 4}

theorem next_bound {f : ℕ → ℝ} {A : MomentGrid} (q : Both N A b z)
    (r : Bounded A) (d : m ≤ N) (u : ‖z‖ ≤ 1) (a : dominated f (fun j => A m (j+1))) :
    ‖z*realPoly N f z‖ ≤ 4*2^m := by
  have x := q.1.next r d u
  have y := q.2.next r d (by rw [Complex.norm_conj]; exact u)
  unfold rowNext at x y
  rw [norm_mul] at x
  rw [norm_mul,Complex.norm_conj] at y
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (a.bound N z) (norm_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [x,y]

theorem right_bounds (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : m < N) (u : ‖z‖ ≤ 1)
    (q : Both N (momentsOf J X Y) b z) (lo : w₀ = 0 ∨ w₀ = 1) (l : Fin 4) :
    ‖z*realPoly N (rightTest (units4 J K l) (units4 J K w₀) (X^(m+1)) (altWord X Y)) z‖ ≤ 8*2^m ∧
    ‖z*realPoly N (rightTest (units4 J K l) (units4 J K w₀) (X^(m+1)) (fun j => (X*Y)^j)) z‖ ≤ 8*2^m := by
  have d : ∀ i, Commute J (altWord X Y i) :=
    fun i => cy.mul_right ((cx.mul_right cy).pow_right i)
  have h := right_dominate s (cx.pow_right (m+1)) d lo l
  have k := right_dominate s (cx.pow_right (m+1)) ((cx.mul_right cy).pow_right) lo l
  have e : (fun i => ctau J (X^(m+1)*altWord X Y i)) =
      (fun i => momentsOf J X Y m (i+1)) := by
    funext i
    rw [momentsOf,pow_succ X,mul_assoc,alt_power]
  rw [e] at h
  have f : Bounded (momentsOf J X Y) := moments_bound s x y
  constructor
  · exact (next_bound q f p.le u h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans
    ((outer_bound q f p k).trans_eq (by rw [pow_succ]; ring))

end Disc

end Sketch
end BGT.Gap.Power.Rotations
