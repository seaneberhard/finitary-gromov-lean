/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscTraceRate
public import PowerGap.DiscChosen

/-! Bounds for simultaneous tests on all radii from power sequences with small trace differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

def arcDebit (h N : ℕ) (ε : ℝ) := firstRate h N * (2*ε) / tol

def progression (F : ℕ → E →L[ℝ] E) :=
  ∃ S T : E →L[ℝ] E, ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ∀ i, F i = S * T^i

omit [FiniteDimensional ℝ E] in
theorem pure_power (q : ‖T‖ ≤ 1) : progression (fun i => T^i) :=
  ⟨1,T,opNorm_le_bound _ zero_le_one (fun x => by simp),q,by simp⟩

omit [FiniteDimensional ℝ E] in
theorem alt_power_series (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) : progression (altWord X Y) :=
  ⟨Y,X*Y,y,mul_small x y,fun _ => rfl⟩

theorem arc_cost {f g : ℕ → ℝ} {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (p : progression F) (t : Thin M (2*ε))
    (a : ∀ i, f i-g i = tau (M*F i)) (m : ℕ) :
    Charge N (arcDebit h N ε*(1/2)^m)
      (fun z => ‖realPoly N f z-realPoly N g z‖ ≤ tol*2^m) := by
  obtain ⟨S,T,r,q,b⟩ := p
  have e : (fun i => f i-g i) = traceSeq T (M*S) := by
    funext i
    rw [a,b,← mul_assoc,tau_comm]
    rfl
  apply chosen_bound (fun z => ‖realPoly N f z-realPoly N g z‖) (fun _ => norm_nonneg _)
  intro z₀ w
  simp only [← realPoly_sub,e]
  exact trace_rate l q (t.right r) w
end Disc

end Sketch
end BGT.Gap.Power.Rotations
