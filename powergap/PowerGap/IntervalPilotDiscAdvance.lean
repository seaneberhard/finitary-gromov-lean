/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotDiscSlopes
public import PowerGap.PilotPrelude

/-! Odd rows and doubling operations each cost one quadratic budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

variable {z₀ : ℕ → ℂ}


omit [FiniteDimensional ℝ E] in
theorem SweepBound.next (a : SweepBound N m z₀ (powerCoeff T x y) ε) (p : 0 ≤ ε) (c : (N:ℝ) ≤ η)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N (m+1) z₀ (powerCoeff T x y) (ε+η) := by
  have b (k : ℕ) (hk : k ∈ range N) := radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk)
  have d : ε*m + N*((m:ℝ)+1) ≤ (ε+η)*((m:ℝ)+1) := by
    linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (m:ℝ)+1),p]
  constructor
  · simp only [down_succ,Nat.cast_succ]
    refine (step_bound a.1 ?_).trans d
    intro k hk
    exact (coeff_poly q r s (b k hk) m).trans (le_add_of_nonneg_right zero_le_one)
  simp only [up_succ,Nat.cast_succ]
  refine (step_bound a.2 ?_).trans d
  intro k hk
  rw [norm_mul,show ‖(m+1:ℂ)‖ = (m:ℝ)+1 by
    norm_cast]
  exact mul_le_of_le_one_right (by positivity) (coeff_unit q r s (b k hk) m)

theorem double_cost {f g c : ℕ → ℂ}
    (a : ∑ k ∈ range N, ‖f k‖ ≤ ε*m) (b : ∑ k ∈ range N, ‖g k‖ ≤ η*m)
    (p : 0 ≤ η) (s : ∀ k ∈ range N, ‖c k‖ ≤ 1) :
    ∑ k ∈ range N, ‖2 * (c k * f k) + g k‖ ≤ (ε+η)*((m+m:ℕ):ℝ) := by
  have t (k : ℕ) (hk : k ∈ range N) :
      ‖2 * (c k * f k) + g k‖ ≤ 2 * ‖f k‖ + ‖g k‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (s k hk)) (by norm_num)
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,← mul_sum,Nat.cast_add]
  linarith only [a,b,mul_nonneg p (Nat.cast_nonneg (α := ℝ) m)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Doubling the complementary triangles and interpolating odd lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

variable {z₀ : ℕ → ℂ}


theorem sweep_both (a : n ≤ N) (l : N ≤ 2^h) (b : n ≤ 2^d)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N n z₀ (powerCoeff T x y) ((2*(d:ℝ)+1) * (((h:ℝ)+1)^2 * N)) := by
  let c := ((h:ℝ)+1)^2 * N
  have p : (N:ℝ) ≤ c := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp))
  have u : 0 ≤ c := (Nat.cast_nonneg N).trans p
  have zero : SweepBound N 0 z₀ (powerCoeff T x y) 0 := by simp [SweepBound,down,up]
  induction d generalizing n y with
  | zero =>
    rw [pow_zero] at b
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact zero.mono (by positivity)
    simpa using zero.next (by norm_num) p q r s w
  | succ d ih =>
    let m := n / 2
    have am : m ≤ N := by omega
    have bm : m ≤ 2^d := by rw [pow_succ] at b; omega
    have h₁ := (ih am bm s (by simp [SweepBound,down,up])).1
    have s' : ‖(T^m) y‖ ≤ 1 :=
      ((T^m).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q m)).trans s)
    have h₂ := (ih am bm s' (by simp [SweepBound,down,up])).2
    have e : (fun j => powerCoeff T x y (m+j)) = powerCoeff T x ((T^m) y) := by
      funext j
      rw [powerCoeff,add_comm m j,pow_add]
      rfl
    have v : ∑ k ∈ range N, ‖hankelSq m (powerCoeff T x y) (z₀ k)‖ ≤ c*m := by
      exact (coeff_rect am (am.trans l) q r s w).trans_eq (by unfold c;ring)
    have even : SweepBound N (m+m) z₀ (powerCoeff T x y) ((2*(d:ℝ)+1)*c+c) := by
      constructor
      · simp only [down_double]
        simpa using double_cost (c := fun _ => 1) h₁ v u (by simp)
      simp only [up_double,e]
      refine double_cost h₂ v u (fun k hk => ?_)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk))
    rcases (show n=m+m ∨ n=m+m+1 by omega) with hx|hx
    · rw [hx]
      exact even.mono (by rw [Nat.cast_succ];linarith only [u])
    rw [hx]
    exact (even.next (by positivity) p q r s w).mono (by rw [Nat.cast_succ];exact le_of_eq (by ring))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First moment of the radial Fourier sums of an arbitrary contraction coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

variable {z₀ : ℕ → ℂ}


def firstRate (h N : ℕ) : ℝ := 4*((h:ℝ)+1)^3*N

theorem coeff_rate (l : N ≤ 2^h)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤ firstRate h N := by
  by_cases p : N = 0
  · simp [p,firstRate]
  obtain ⟨D,U⟩ := sweep_both le_rfl l l q r s w
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [mul_sum]
  have A (k : ℕ) : (N:ℝ)*‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤
      ‖down N (powerCoeff T x y) (z₀ k)‖ + ‖up N (powerCoeff T x y) (z₀ k)‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [up,add_sub_cancel,norm_mul,Complex.norm_natCast]
  refine (sum_le_sum fun k _ => A k).trans ?_
  rw [sum_add_distrib]
  unfold firstRate
  linarith only [D,U,show 0 ≤ ((h:ℝ)+1)^2*(N:ℝ)^2 by positivity]

omit [FiniteDimensional ℝ E] in
theorem bilinear_norm (e : 0 ≤ ε)
    (q : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪x,M y⟫ ≤ ε) : ‖M‖ ≤ ε := by
  refine opNorm_le_of_unit_norm e (fun y hy => ?_)
  by_cases a : ‖M y‖ = 0
  · exact a.le.trans e
  have r : ‖‖M y‖⁻¹ • M y‖ ≤ 1 := by simp [norm_smul,inv_mul_cancel₀ a]
  have h := q _ _ r hy.le
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ a,one_mul] at h
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Real operator duality for a sum of complex polynomials. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

variable {z₀ : ℕ → ℂ}


variable {u : ℕ → ℂ}

theorem unit_choice (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (t*z).re = ‖z‖ := by
  by_cases p : z = 0
  · exact ⟨0,by simp,by simp [p]⟩
  have b := norm_ne_zero_iff.mpr p
  refine ⟨conj z / ‖z‖,?_,?_⟩
  · simp [div_self b]
  rw [div_mul_eq_mul_div,mul_comm (conj z),multiply_conj,← Complex.ofReal_div,
    Complex.ofReal_re,sq,mul_div_cancel_right₀ _ b]

def dualOp (T : E →L[ℝ] E) (N : ℕ) (u z₀ : ℕ → ℂ) :=
  ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re • T^i

theorem dual_eq (f : ℕ → ℝ) (N : ℕ) (u z₀ : ℕ → ℂ) :
    ∑ k ∈ range N, (u k * realPoly N f (z₀ k)).re =
      ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re * f i := by
  simp only [realPoly,poly,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm (↑(f i):ℂ),← mul_assoc,Complex.mul_re]
  simp

theorem dual_norm (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (s : ∀ k, ‖u k‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ‖dualOp T N u z₀‖ ≤ firstRate h N := by
  refine bilinear_norm (by unfold firstRate; positivity) ?_
  intro x y a b
  refine le_trans ?_ (coeff_rate l q a b w)
  have d : ⟪x,dualOp T N u z₀ y⟫ =
      ∑ k ∈ range N, (u k * realPoly N (powerCoeff T x y) (z₀ k)).re := by
    rw [dual_eq]
    simp only [dualOp,sum_apply,smul_apply,
      inner_sum,real_inner_smul_right,powerCoeff]
  rw [d]
  refine sum_le_sum fun k _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (s k)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The radial first moment for any trace-class error tested against powers of a contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

variable {z₀ : ℕ → ℂ}


omit [FiniteDimensional ℝ E] in
theorem thin_dual (p : Thin A ε) (v : 0 < η) (m : ‖M‖ ≤ η) :
    tau (M*A) ≤ η*ε := by
  have r : ‖η⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ v,mul_one]
    exact m
  have a := (le_abs_self _).trans (p _ r)
  rwa [smul_mul_assoc,map_smul,smul_eq_mul,inv_mul_le_iff₀ v] at a

def traceSeq (T A : E →L[ℝ] E) (i : ℕ) := tau (T^i*A)

theorem trace_rate (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (p : Thin A ε)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (traceSeq T A) (z₀ k)‖ ≤ firstRate h N * ε := by
  by_cases n : N = 0
  · simp [n,firstRate]
  choose u s r using fun k => unit_choice (realPoly N (traceSeq T A) (z₀ k))
  refine le_trans ?_ (thin_dual p (by unfold firstRate; positivity) (dual_norm l q s w))
  refine le_of_eq ?_
  simp_rw [← r]
  rw [dual_eq]
  simp only [dualOp,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,traceSeq]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! To ensure goodness on every radius it suffices to bound every independent choice of a point on each one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem choose_arc (F : ℂ → ℝ) (e : ℝ) (w : ℂ) :
    ∃ z, OnRadius w z ∧ (F z ≤ e → ∀ v, OnRadius w v → F v ≤ e) := by
  by_cases a : ∀ v, OnRadius w v → F v ≤ e
  · exact ⟨w,⟨1,zero_le_one,le_rfl,Or.inl (by simp)⟩,fun _ => a⟩
  push Not at a
  obtain ⟨z,p,q⟩ := a
  exact ⟨z,p,fun t => False.elim ((not_le.mpr q) t)⟩

theorem chosen_bound (F : ℂ → ℝ) (p : ∀ z, 0 ≤ F z)
    (v : ∀ z₀ : ℕ → ℂ, (∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) →
      ∑ k ∈ range N, F (z₀ k) ≤ ε) (m : ℕ) :
    Charge N (ε/tol*(1/2)^m) (fun z => F z ≤ tol*2^m) := by
  choose z a b using fun k => choose_arc F (tol*2^m) (phase N k)
  have q := tol_pos
  refine ⟨fun k => F (z k)/tol*(1/2)^m,?_,?_⟩
  · rw [← sum_mul,← sum_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (v z (fun k _ => a k)) q.le) (by positivity)
  intro k _
  refine ⟨mul_nonneg (div_nonneg (p _) q.le) (by positivity),fun t => b k ?_⟩
  dsimp only at t
  rwa [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,
    div_le_iff₀ q,mul_comm _ tol] at t
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bounds for simultaneous tests on all radii from power sequences with small trace differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Simultaneous good-phase hypotheses for all screened terms in one order of the letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

def regular (N : ℕ) (P J K X Y : E →L[ℝ] E) (z : ℂ) : Prop :=
  ∀ l : Fin 4,
    (fixedTests z N P (units4 J K l) (fun i => (Y*X)^i) ∧
     fixedTests z N P (units4 J K l) (altWord X Y)) ∧
    ∀ w : Fin 4,
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (altWord X Y) m) ∧
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (fun i => (X*Y)^i) m)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The radial first moment budget covers every screened test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

theorem left_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (p : ‖S‖ ≤ 1) (f : progression F) :
    Charge N (arcDebit h N ε) (fun z => fixedTests z N P S F) := by
  have d : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right p
  have a : Thin (adjoint S - adjoint (P*S)) (2*ε) := by
    rw [← map_sub]
    exact fun Z u => (d.adj Z u).trans (by linarith)
  have b (i : ℕ) : leftTest S F i-leftTest (P*S) F i = tau ((adjoint S-adjoint (P*S))*F i) := by
    rw [sub_mul,map_sub]
    rfl
  simpa only [fixedTests,pow_zero,mul_one] using arc_cost l f a b 0

theorem right_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε) (x : ‖X‖ ≤ 1)
    (p : ‖S‖ ≤ 1) (q : ‖A‖ ≤ 1) (f : progression F) :
    Charge N (2*arcDebit h N ε) (fun z => ∀ m ≤ N, variedTests z N P S A X F m) := by
  have v := tol_pos
  refine row_charge (R := fun m z => variedTests z N P S A X F m)
    (c := arcDebit h N ε) (by unfold arcDebit firstRate; positivity) ?_ _
  intro m
  have d : Thin (adjoint A*X^(m+1)*S-adjoint (P*A)*X^(m+1)*(P*S)) (2*ε) := by
    intro D h
    rw [tau_comm,sub_mul,map_sub,two_mul]
    exact two_trace_change u t p q h (pow_small x _)
  unfold variedTests
  refine arc_cost l f d ?_ m
  intro i
  rw [sub_mul,map_sub]
  rfl

theorem regular_arc (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (c : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Charge N (72*arcDebit h N ε) (regular N P J K X Y) := by
  have r := units4_bound c
  have a := alt_power_series x y
  have b := pure_power (mul_small y x)
  have d := pure_power (mul_small x y)
  have z := four_charge (fun i =>
    ((left_arc l t e (r i) b).and (left_arc l t e (r i) a)).and
      (four_charge (fun j =>
        (right_arc l u t e x (r i) (r j) a).and (right_arc l u t e x (r i) (r j) d))))
  exact z.mono (le_of_eq (by ring)) fun _ v => v
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Only test the error for prefixes already controlled by induction. The first two entries are always tested. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

def TightRows (A B : MomentGrid) (m k : ℕ) : Prop :=
  sizeTail A 0 k ≤ 1 ∧ sizeTail B 1 k ≤ 2 ∧
  sizeTail A m k ≤ 2^m ∧ sizeTail A (m+1) k ≤ 2^(m+1)

def StepMeets (L : ℕ) (ε : ℝ) (A B : MomentGrid) : Prop :=
  ∀ m ≤ L, ∀ k < L, k ≤ 1 ∨ TightRows A B m k →
    ∑ j ∈ range (k+1), ‖loopDefect A B m j‖ ≤ ε*2^m

theorem StepMeets.early (p : StepMeets L ε A B) (hi : 2 ≤ L) :
    Meets 2 ε A B := fun m h => p m (by omega) 1 hi (Or.inl le_rfl)

theorem StepMeets.triangular (p : StepMeets L ε A B) (a : A 0 0 = 1) (i : m ≤ L)
    (r : k+1 ≤ L) (t : TightRows A B m k) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e := p m i k r (Or.inr t)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An induction on controlled prefixes closes the two recurrences together. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

variable {b : Bool}

theorem mixed_tail_power (b : Bool) (m : ℕ) : mixedTail b m ≤ 2^m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | k+2 =>
    rw [mixedTail,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem tight_step (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k)
    (u : m+(k+1) ≤ L+1) : TightRows A B m k := by
  have f (i : ℕ) (h : i+k ≤ L+1) := (x i h).trans (mixed_tail_power _ _)
  refine ⟨by simpa using f 0 (by omega),?_,f _ (by omega),f _ (by omega)⟩
  simpa using (y 1 (by omega)).trans (mixed_tail_power _ _)

theorem MixedWithin.step_local (p : StepMeets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r (tight_step x y u)).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem local_recursion (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step_local p q a d x y l,MixedWithin.step_local r q d a y x l⟩

theorem local_summable (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (local_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Radial row polynomials for the two orders of the letters. The last endpoint is kept separate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def row (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) := poly N (A m) z - A m 0

def rowNext (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :=
  z*poly N (fun j => A m (j+1)) z

theorem endpoint (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :
    rowNext N A m z = row N A m z + A m N * z^N := by
  have d := poly_append 1 N (A m) z
  rw [add_comm 1,poly_succ,pow_one,show poly 1 (A m) z = A m 0 by simp [poly]] at d
  simp_rw [add_comm 1] at d
  unfold row rowNext
  linear_combination -d

theorem row_zero (p : 0 < N) (A : MomentGrid) (m : ℕ) : row N A m 0 = 0 := by
  rw [row,poly,sum_eq_single_of_mem 0 (mem_range.mpr p),pow_zero,mul_one,sub_self]
  intro i _ hi
  rw [zero_pow hi,mul_zero]

def Round (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ ≤ mixedTail b m

def Both (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  Round N A b z ∧ Round N A b (conj z)

def Bounded (A : MomentGrid) := ∀ m i, ‖A m i‖ ≤ 1

theorem Round.full (a : Round N A b z) (f : Bounded A) (d : m ≤ N) :
    ‖poly N (A m) z‖ ≤ 2*2^m := by
  have r := (norm_le_norm_sub_add (poly N (A m) z) (A m 0)).trans
    (add_le_add ((a m d).trans (mixed_tail_power _ _)) (f m 0))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

theorem Round.next (a : Round N A b z) (f : Bounded A) (d : m ≤ N) (u : ‖z‖ ≤ 1) :
    ‖rowNext N A m z‖ ≤ 2*2^m := by
  rw [endpoint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  have y := mul_le_of_le_one_right (norm_nonneg (A m N)) (pow_le_one₀ (norm_nonneg _) u (n := N))
  have r := add_le_add ((a m d).trans (mixed_tail_power _ _)) (y.trans (f m N))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A finite system of continuous inequalities can be propagated once every weak solution improves to a strict solution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

structure Fence (P Q : ℂ → Prop) : Prop where
  closed : IsClosed {z | P z}
  opened : IsOpen {z | Q z}
  include' : ∀ z, Q z → P z

variable {P Q P' Q' : ℂ → Prop}

theorem Fence.and (a : Fence P Q) (b : Fence P' Q') :
    Fence (fun z => P z ∧ P' z) (fun z => Q z ∧ Q' z) :=
  ⟨a.closed.inter b.closed,a.opened.inter b.opened,
    fun z v => ⟨a.include' z v.1,b.include' z v.2⟩⟩

theorem Fence.conjugate (a : Fence P Q) :
    Fence (fun z => P (conj z)) (fun z => Q (conj z)) :=
  ⟨a.closed.preimage Complex.continuous_conj,a.opened.preimage Complex.continuous_conj,
   fun z => a.include' (conj z)⟩

theorem Fence.travel (a : Fence P Q) (e : 0 ≤ ρ) (u : ℂ) (v : P 0)
    (r : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → P (s*u) → Q (s*u)) : P (ρ*u) := by
  let L : Set ℂ := (fun s : ℝ => (s:ℂ)*u) '' Set.Icc (0:ℝ) ρ
  have conn : IsPreconnected L :=
    isPreconnected_Icc.image _ ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have all : L ⊆ {z | Q z} ∪ {z | P z}ᶜ := by
    rintro _ ⟨s,⟨x,y⟩,rfl⟩
    by_cases h : P (s*u)
    · exact Or.inl (r s x y h)
    exact Or.inr h
  have init : (L ∩ {z | Q z}).Nonempty := by
    refine ⟨0,⟨0,⟨le_rfl,e⟩,by simp⟩,?_⟩
    simpa using r 0 le_rfl e (by simpa)
  have q := conn.subset_left_of_subset_union a.opened a.closed.isOpen_compl
    (Set.disjoint_left.mpr fun z h f => f (a.include' z h)) all init
  exact a.include' _ (q ⟨ρ,⟨e,le_rfl⟩,rfl⟩)

def StrictRound (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ < mixedTail b m

theorem round_fence (N : ℕ) (A : MomentGrid) (b : Bool) :
    Fence (Round N A b) (StrictRound N A b) := by
  have cont (m : ℕ) : Continuous (fun z => ‖row N A m z‖) := by
    unfold row poly
    fun_prop
  constructor
  · simp only [Round,Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le (cont m) continuous_const
  · have h : IsOpen (⋂ m ∈ range (N+1), {z | ‖row N A m z‖ < mixedTail b m}) :=
      isOpen_biInter_finset fun m _ => isOpen_lt (cont m) continuous_const
    simpa only [StrictRound,Set.ofPred_forall,mem_range,Nat.lt_succ_iff] using h
  exact fun _ f m u => (f m u).le

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On the boundary of the bootstrap bounds the moment equation gives a strict improvement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def residual (N : ℕ) (A B : MomentGrid) (m : ℕ) (z : ℂ) :=
  poly N (A 0) z * rowNext N A m z - poly N (B 1) z * (z * poly N (A (m+1)) z)

theorem Round.head (r : Round N A b z) (a : MixedStart A b) (u : m+1 ≤ N) :
    ‖poly N (A (m+1)) z‖ ≤ mixedHead b m + mixedTail b (m+1) :=
  (norm_le_norm_sub_add _ (A (m+1) 0)).trans
    ((add_le_add (r _ u) (a.2 m)).trans_eq (add_comm _ _))

theorem advance_eq (a : A 0 0 = 1) (N m : ℕ) (B : MomentGrid) (z : ℂ) :
    row N A m z =
      (residual N A B m z - poly N (A 0) z*(A m N*z^N)) +
      poly N (B 1) z * (z*poly N (A (m+1)) z) - row N A 0 z * row N A m z := by
  rw [residual,endpoint,row,row,a]
  ring

theorem Round.advance (p : Round N A b z) (q : Round N B (!b) z)
    (a : MixedStart A b) (d : MixedStart B (!b)) (u : m < N) (f : Bounded A)
    (v : ‖z‖ ≤ 1) (ep : ‖z‖^N ≤ tol) (r : ‖residual N A B m z‖ ≤ 1/10000*2^m) :
    ‖row N A m z‖ < mixedTail b m := by
  have g : ‖poly N (A 0) z‖ ≤ 2 := by simpa using p.full f (Nat.zero_le N)
  have e : ‖poly N (A 0) z * (A m N*z^N)‖ ≤ 2 * tol := by
    rw [norm_mul,norm_mul,norm_pow]
    exact mul_le_mul g ((mul_le_of_le_one_left (by positivity) (f _ _)).trans ep)
      (by positivity) (by norm_num)
  have r' : ‖residual N A B m z - poly N (A 0) z * (A m N*z^N)‖ < 1/1000 * 2^m := by
    refine (norm_sub_le _ _).trans_lt ((add_le_add r e).trans_lt ?_)
    unfold tol
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
  rw [advance_eq a.1 N m B z]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  rw [norm_mul,norm_mul,norm_mul]
  have y := q.head d (by omega : 0+1 ≤ N)
  have t := (mul_le_of_le_one_left (norm_nonneg (poly N (A (m+1)) z)) v).trans
    (p.head a u)
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le r'
    (mul_le_mul y t (by positivity) ((norm_nonneg _).trans y)))
      (mul_le_mul (p 0 (by omega)) (p m u.le) (norm_nonneg _) (mixedTail_nonneg _ _)))
    (mixed_advance b m)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
