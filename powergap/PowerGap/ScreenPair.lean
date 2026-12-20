/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarEntry
public import PowerGap.ShieldedRule

/-! An error in either trace is multiplied by the other trace. Keep that factor for the moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem pair_change_sum {a b a' b' x y : ℝ} (p : 0 ≤ ε)
    (f : |a-a'| ≤ ε) (g : |b-b'| ≤ ε+ε) (h : |a| ≤ x) (k : |b| ≤ y) :
    |a*b-a'*b'| ≤ 2*ε*(x+y+ε) := by
  have h' := (abs_sub a (a-a')).trans (add_le_add h f)
  rw [sub_sub_cancel] at h'
  rw [show a*b-a'*b'=(a-a')*b+a'*(b-b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have z := (abs_nonneg _).trans k
  refine (add_le_add (mul_le_mul f k (abs_nonneg _) p)
    (mul_le_mul h' g (abs_nonneg _) ((abs_nonneg _).trans h'))).trans ?_
  linarith only [mul_nonneg p z]

theorem two_trace_change (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (s : ‖S‖ ≤ 1) (a : ‖A‖ ≤ 1) (d : ‖D‖ ≤ 1) (x : ‖X‖ ≤ 1) :
    |tau (adjoint A*X*S*D)-tau (adjoint (P*A)*X*(P*S)*D)| ≤ ε+ε := by
  have l : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right s
  have g : Thin (A-P*A) ε := by simpa only [sub_mul,one_mul] using t.right a
  have h : |tau (adjoint A*X*S*D)-tau (adjoint A*X*(P*S)*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← mul_sub]
    exact l.sandwich (mul_small ((adjoint.norm_map _).le.trans a) x) d
  have k : |tau (adjoint A*X*(P*S)*D)-tau (adjoint (P*A)*X*(P*S)*D)| ≤ ε := by
    rw [← map_sub,← sub_mul,← sub_mul,← sub_mul,← map_sub,mul_assoc,mul_assoc,tau_comm]
    exact g.adj _ (mul_small x (mul_small (mul_small p s) d))
  exact (abs_sub_le _ _ _).trans (add_le_add h k)

theorem screen_pair (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 1) (d : ‖D‖ ≤ 1)
    (cx : Commute J X) (cm : Commute J M) (cd : Commute J D)
    {i : Fin 4} (lo : i = 0 ∨ i = 1) (j : Fin 4) :
    |tracePair (units4 J K j) (adjoint (units4 J K i)*X) M D -
      tracePair (screen P (units4 J K) j) (adjoint (screen P (units4 J K) i)*X) M D| ≤
      2*ε*(‖ctau J M‖ + ‖ctau J (X*D)‖ + ε) := by
  refine pair_change_sum ep ?_ (two_trace_change p t (units4_bound s j) (units4_bound s i) d x)
    (unit_entry s cm j) (mixed_entry s cx cd lo j)
  have h : Thin (units4 J K j-P*units4 J K j) ε := by
    simpa only [sub_mul,one_mul] using t.right (units4_bound s j)
  rw [← map_sub,← sub_mul,← map_sub,tau_comm]
  exact h.adj M m

end Sketch
end BGT.Gap.Power.Rotations
