/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscPowers
public import PowerGap.BulkCharge

/-! Two consequences of the same screening argument. The excess estimate will allow a smaller exceptional subspace. -/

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

def Strong (N M L : ℕ) (V : Rot E) : Prop :=
  Light M V ∧ ∃ m : ℕ, M ≤ m ∧ m+m < N ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧
    (N:ℝ)*ρ^m ≤ 1/8 ∧ ∑ i ∈ range N, Bulk.excess (signal m V (ρ*phase N i)) ≤ L

def AtLevel (t l : ℕ) (V : Rot E) : Prop :=
  Strong (t^(l+6)) (t^l) (t^(prefixDegree l)) V

theorem Window.strong [Nontrivial E] (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V) : Strong N M₀ L V := by
  refine ⟨w.estimate f g a d r q t,?_⟩
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine ⟨m,lm,mn,ρ,e,j,l,sc.trim.trans (by norm_num),?_⟩
  refine le_trans (sc.total e j ?_ A fee ?_) (Bulk.arc_budget np lp w.cost sc.wide)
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

end Disc

end Sketch
end BGT.Gap.Power.Rotations
