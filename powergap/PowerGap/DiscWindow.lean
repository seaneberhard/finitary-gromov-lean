/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnSet
public import PowerGap.DiscUniform

/-! The high-order square-sum estimate only uses the linear trace estimate for the short prefix. -/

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

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

structure Window (N M L h : ℕ) (ε : ℝ) : Prop where
  high : 12 ≤ N
  length : N ≤ 2^h
  long : M ≤ N
  short : L ≤ M
  divides : L ∣ N
  positive : 0 < L
  cost : 45*(N:ℝ)/L * (2*h+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000
  cut : ∃ m : ℕ, M ≤ m ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
    Quiet N m h ρ (45*(N:ℝ)/L)

theorem Window.estimate [Nontrivial E] (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V) : Light M₀ V := by
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine trim_light np (by omega : m ≤ N) lm e j l (sc.energy e j (by positivity) w.cost ?_ A fee ?_)
  · intro z hz
    have eq : ‖(ρ:ℂ)*z‖ = ρ := by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    have a := t.uniform (eq.le.trans j) (by rw [eq]; exact k) ll w.divides lp
      (by rw [eq]; exact l.trans (pow_le_pow_of_le_one e j w.short))
    refine (add_le_add_left a 1).trans ?_
    have b : (L:ℝ) ≤ N := by exact_mod_cast ll
    have lp' : 0 < (L:ℝ) := by positivity
    field_simp
    linarith only [b]
  intro i hi
  exact ⟨(ok i hi).1,fun h => good_signal w.high f g a d r e j k
    (phase_norm np i) ((ok i hi).2 h)⟩

theorem tiny_of_step (p : StepMeets L δ A₀ B₀) (q : StepMeets L δ B₀ A₀) (e : δ ≤ 1/1000)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i) :
    Tiny L V := by
  have l := local_summable p q e a d
  simp_rw [r] at l
  exact (sum_le_sum fun i _ => coeff_le V J i).trans l

end Disc

end Sketch
end BGT.Gap.Power.Rotations
