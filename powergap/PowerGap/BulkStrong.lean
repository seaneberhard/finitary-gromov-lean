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

set_option exponentiation.threshold 25000000

/-- In large dimension, retain the full rank saving in the charge instead
of estimating the rank fraction by the reciprocal of the prefix length. -/
theorem direct_excess_bound {J : ℕ} (n : N ≤ 2^h) (large : 2 ≤ J)
    (pos : 0 ≤ ε)
    (fee : 10^30*((h:ℝ)+1)^4*(N:ℝ)*ε ≤ (J:ℝ)) :
    (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (J:ℝ) := by
  have a : (N:ℝ)*(1/2:ℝ)^h ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast n
  have b : 2 ≤ (J:ℝ) := by exact_mod_cast large
  have q : 0 ≤ ((h:ℝ)+1)^4*(N:ℝ)*ε := by positivity
  have c : 2*((2*(h:ℝ)+2)*(144*arcDebit h N ε)) ≤ (J:ℝ) := by
    unfold arcDebit firstRate tol
    linarith only [q,fee]
  linarith only [a,b,c]

theorem direct_excess_powers {t l : ℕ} (big : 6000001 ≤ t) (bound : l ≤ 800000)
    (length : t^(l+6) ≤ 2^(t^2)) (pos : 0 ≤ ε)
    (scale : (↑(t^570000:ℕ):ℝ)*ε ≤ 1) :
    (↑(t^(l+6):ℕ):ℝ)*(1/2:ℝ)^(t^2) +
      (2*(↑(t^2:ℕ):ℝ)+2)*(144*arcDebit (t^2) (t^(l+6)) ε) ≤ (↑(t^250000:ℕ):ℝ) := by
  apply direct_excess_bound length (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)) pos
  have q := return_room (n := l+6) (m := 410000) big (by omega)
  refine (mul_le_mul_of_nonneg_right q pos).trans ?_
  rw [← Nat.cast_pow,← pow_mul,show 410000*2 = 250000+570000 by decide,pow_add,Nat.cast_mul,mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) (t^250000))

theorem direct_excess_rank {t d r : ℕ} (big : 6000001 ≤ t)
    (dim : t^2850000 ≤ d) (small : r ≤ t^2260000) :
    (↑(t^570000:ℕ):ℝ)*(4*(r:ℝ)*(d:ℝ)⁻¹) ≤ 1 := by
  have p : 0 < t := by omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast (pow_pos p 2850000).trans_le dim
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ dp,one_mul]
  have a : t^570000*(4*r) ≤ d := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 4 ≤ t) small)).trans ?_
    rw [← pow_succ',← pow_add]
    exact (Nat.pow_le_pow_right p (by decide)).trans dim
  exact_mod_cast a

/-- Above this dimension the exceptional proportion is much smaller
than the square root estimate used in the first trace calculation. -/
def excessDegree (t d l : ℕ) := if t^2850000 ≤ d then 250000 else prefixDegree l

theorem Window.rank_excess {t l d : ℕ}
    (w : Window (t^(l+6)) (t^l) (t^(prefixDegree l)) (t^2) ε)
    (big : 6000001 ≤ t) (bound : l ≤ 800000) (pos : 0 ≤ ε)
    (saving : t^2850000 ≤ d → (↑(t^570000:ℕ):ℝ)*ε ≤ 1) :
    (↑(t^(l+6):ℕ):ℝ)*(1/2:ℝ)^(t^2) +
      (2*(↑(t^2:ℕ):ℝ)+2)*(144*arcDebit (t^2) (t^(l+6)) ε) ≤
      (↑(t^(excessDegree t d l):ℕ):ℝ) := by
  unfold excessDegree
  split
  · exact direct_excess_powers big bound w.length pos (saving (by assumption))
  obtain ⟨_,_,_,_,_,_,_,sc⟩ := w.cut
  exact Bulk.arc_budget (pow_pos (by omega : 0 < t) (l+6)) w.positive w.cost sc.wide

def AtLevel (t l : ℕ) (V : Rot E) : Prop :=
  Strong (t^(l+6)) (t^l) (t^(excessDegree t (finrank ℝ E) l)) V

theorem Window.strong [Nontrivial E] {L₂ : ℕ} (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V)
    (fee₂ : (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (L₂:ℝ)) : Strong N M₀ L₂ V := by
  refine ⟨w.estimate f g a d r q t,?_⟩
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine ⟨m,lm,mn,ρ,e,j,l,sc.trim.trans (by norm_num),?_⟩
  refine le_trans (sc.total e j ?_ A fee ?_) fee₂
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
