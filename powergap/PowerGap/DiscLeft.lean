/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDominate
public import PowerGap.DiscRows
public import PowerGap.ConjugateMoments

/-! Unscreened first factors are controlled by the two conjugate phase bounds on rows zero and one. -/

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

theorem outer_bound {f : ℕ → ℝ} {A : MomentGrid} (q : Both N A b z)
    (r : Bounded A) (d : m ≤ N) (a : dominated f (A m)) :
    ‖realPoly N f z‖ ≤ 4*2^m := by
  refine (a.bound N z).trans ?_
  linarith only [q.1.full r d,q.2.full r d]

theorem left_bounds (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : 1 ≤ N)
    (q : Both N (momentsOf J X Y) b z) (r : Both N (momentsOf J Y X) (!b) z) (l : Fin 4) :
    ‖realPoly N (leftTest (units4 J K l) (fun i => (Y*X)^i)) z‖ ≤ 8 ∧
    ‖realPoly N (leftTest (units4 J K l) (altWord X Y)) z‖ ≤ 8 := by
  have a : ∀ i, Commute J ((Y*X)^i) := (cy.mul_right cx).pow_right
  have d : ∀ i, Commute J (altWord X Y i) :=
    fun i => cy.mul_right ((cx.mul_right cy).pow_right i)
  have h := left_dominate s a l
  have k := left_dominate s d l
  have e : (fun i => ctau J ((Y*X)^i)) = momentsOf J X Y 0 := by
    funext i
    rw [momentsOf,pow_zero,one_mul,ctau_swap s cx]
  have g : (fun i => ctau J (altWord X Y i)) = momentsOf J Y X 1 := by
    funext i
    rw [momentsOf,pow_one,ctau_alt s cy]
  rw [e] at h
  rw [g] at k
  constructor
  · exact (outer_bound q (moments_bound s x y) (Nat.zero_le _) h).trans (by norm_num)
  exact (outer_bound r (moments_bound s y x) p k).trans (by norm_num)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
