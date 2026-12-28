/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeamProduct
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor

/-! Chebyshev polynomials indexed by natural numbers and the derivative identity. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

def T : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => 2*X*T (n+1) - T n

def U : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2*X
  | n+2 => 2*X*U (n+1) - U n

theorem recT (n : ℕ) : T (n+2) = 2*X*T (n+1) - T n := by rw [T]

theorem recU (n : ℕ) : U (n+2) = 2*X*U (n+1) - U n := by rw [U]

theorem link (n : ℕ) : U (n+1) - X * U n = T (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [U,U,T]; ring
  | one => simp only [T,U]; ring
  | more n a b =>
    rw [recT (n+1), ← a, ← b, recU (n+1), recU n]
    ring

theorem companion (n : ℕ) : U (n+2) = 2*T (n+2) + U n := by
  rw [← link (n+1), recU n]
  ring

theorem derivative_T (n : ℕ) : derivative (T (n+1)) = (↑(n+1) : ℝ[X]) * U n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,U]
  | one =>
    simp only [T,U,map_sub,derivative_mul,derivative_X,derivative_one,derivative_ofNat,
      Nat.cast_add,Nat.cast_one]
    ring
  | more n a b =>
    rw [recT (n+1),map_sub,derivative_mul,derivative_mul,derivative_X,derivative_ofNat,
      a,b,← link (n+1), recU n]
    push_cast
    ring

theorem degree_T (n : ℕ) : (T n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n a b =>
    rw [T]
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le b |>.trans ?_)) ?_
    · simp; omega
    · omega

end Growth.ScalarGrid.Window

end

/-! Derivative bounds at a point from values of the lower Chebyshev polynomials there. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

def atOrder (h : ℕ) (x : ℝ) (P : ℝ[X]) : ℝ := (derivative^[h] P).eval x

theorem order_succ (x : ℝ) (P : ℝ[X]) (h : ℕ) :
    atOrder (h+1) x P = atOrder h x (derivative P) :=
  congrArg (eval x) (Function.iterate_succ_apply _ _ _)

theorem order_add (x : ℝ) (P Q : ℝ[X]) (h : ℕ) :
    atOrder h x (P+Q) = atOrder h x P + atOrder h x Q := by
  induction h generalizing P Q with
  | zero => exact eval_add
  | succ h ih => rw [order_succ,map_add,ih,← order_succ,← order_succ]

theorem order_two (x : ℝ) (P : ℝ[X]) (h : ℕ) :
    atOrder h x (2*P) = 2*atOrder h x P := by
  rw [two_mul,order_add,two_mul]

theorem companion_estimate {M : ℝ} (v : ∀ n ≤ N, |atOrder h x (T n)| ≤ M) (le : n ≤ N) :
    |atOrder h x (U n)| ≤ (n+1:ℝ)*M := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [U,T] using v 0 le
  | one =>
    have c : U 1 = 2*T 1 := by rw [U,T]
    rw [c,order_two,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [Nat.cast_one, show (1:ℝ)+1=2 by norm_num]
    exact mul_le_mul_of_nonneg_left (v 1 le) (by norm_num : (0:ℝ) ≤ 2)
  | more n ih _ =>
    rw [companion,order_add,order_two]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (v _ le) (by norm_num)) (ih (by omega))).trans
    push_cast
    exact le_of_eq (by ring)

theorem derivative_estimate {M : ℝ} (v : ∀ n ≤ N, |(T n).eval x| ≤ M)
    (m : 0 ≤ M) (h : ℕ) (n : ℕ) (le : n ≤ N) :
    |atOrder h x (T n)| ≤ ((N:ℝ)^2)^h * M := by
  induction h generalizing n with
  | zero => simpa [atOrder] using v n le
  | succ h ih =>
    rw [order_succ]
    cases n with
    | zero => simp only [T,derivative_one,atOrder,iterate_derivative_zero,eval_zero,abs_zero]; positivity
    | succ n =>
      have el := companion_estimate (N := N) (x := x) (h := h) ih (by omega : n ≤ N)
      rw [derivative_T]
      have rewrite (P : ℝ[X]) : atOrder h x (↑(n+1)*P) = (↑(n+1):ℝ)*atOrder h x P := by
        rw [atOrder,iterate_derivative_natCast_mul,eval_mul,eval_natCast]; rfl
      rw [rewrite,abs_mul,abs_of_pos (by positivity : (0:ℝ) < ↑(n+1))]
      push_cast
      apply (mul_le_mul_of_nonneg_left el (by positivity : (0:ℝ) ≤ n+1)).trans
      have b : (n:ℝ)+1 ≤ N := by exact_mod_cast le
      rw [← mul_assoc,← sq, pow_succ' _ h,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2) (by positivity)

end Growth.ScalarGrid.Window

end

/-! Taylor coefficients inherit the derivative bound without further constants. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

theorem factorial_identity (h : ℕ) (x : ℝ) (P : ℝ[X]) :
    (h.factorial:ℝ) * (taylor x P).coeff h = atOrder h x P := by
  rw [taylor_coeff, atOrder, ← factorial_smul_hasseDeriv]
  change _ = eval x (h.factorial • (hasseDeriv h P))
  rw [nsmul_eq_mul,eval_mul,eval_natCast]

theorem taylor_estimate {M : ℝ} (v : ∀ n ≤ N, |(T n).eval x| ≤ M)
    (m : 0 ≤ M) (h : ℕ) :
    |(taylor x (T N)).coeff h| ≤ ((N:ℝ)^2)^h * M := by
  apply le_trans _ (derivative_estimate v m h N le_rfl)
  rw [← factorial_identity,abs_mul,abs_of_pos (by positivity : 0 < (h.factorial:ℝ))]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos h)

theorem on_circle (n : ℕ) (t : ℝ) : (T n).eval (Real.cos t) = Real.cos (n*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n a b =>
    rw [recT,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,a,b,mul_assoc, mul_comm (Real.cos t),
        ← mul_assoc,Real.two_mul_cos_mul_cos]
    push_cast
    rw [show (n+1:ℝ)*t - t = n*t by ring, show (n+1:ℝ)*t + t = (n+2)*t by ring]
    ring

theorem unit_bound (n : ℕ) (hx : -1 ≤ x) (hy : x ≤ 1) : |(T n).eval x| ≤ 1 := by
  have b := on_circle n (Real.arccos x)
  rw [Real.cos_arccos hx hy] at b
  rw [b]
  exact Real.abs_cos_le_one _

theorem plateau (N h : ℕ) (hx : -1 ≤ x) (hy : x ≤ 1) :
    |(taylor x (T N)).coeff h| ≤ ((N:ℝ)^2)^h := by
  simpa using taylor_estimate (N := N) (fun n _ => unit_bound n hx hy) zero_le_one h

end Growth.ScalarGrid.Window

end

/-! Exact hyperbolic evaluation and a lower bound for the normalizing factor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

theorem eval_rec (n : ℕ) (x : ℝ) :
    (T (n+2)).eval x = 2*x*(T (n+1)).eval x - (T n).eval x := by
  rw [recT,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]

theorem increasing (p : 1 ≤ x) : Monotone fun n : ℕ => (T n).eval x := by
  apply monotone_nat_of_le_succ
  have a : ∀ n, 1 ≤ (T n).eval x ∧ (T n).eval x ≤ (T (n+1)).eval x := by
    intro n
    induction n with
    | zero => simpa [T] using p
    | succ n ih =>
      have pos := ih.1.trans ih.2
      refine ⟨pos,?_⟩
      rw [eval_rec]
      nlinarith only [ih.2, mul_nonneg (sub_nonneg.mpr p) (zero_le_one.trans pos)]
  exact fun n => (a n).2

theorem below (p : 1 ≤ x) (N : ℕ) : 1 ≤ (T N).eval x := by
  simpa only [T,eval_one] using increasing p (Nat.zero_le N)

theorem boundary (p : 1 ≤ x) (N h : ℕ) :
    |(taylor x (T N)).coeff h| ≤ ((N:ℝ)^2)^h * (T N).eval x := by
  apply taylor_estimate _ (zero_le_one.trans (below p N))
  intro n hn
  rw [abs_of_nonneg (zero_le_one.trans (below p n))]
  exact increasing p hn

theorem pair_value {a b : ℝ} (sum : a+b=2*x) (unit : a*b=1) (n : ℕ) :
    2*(T n).eval x = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [T]
  | one => simpa only [T,eval_X,pow_one] using sum.symm
  | more n h k =>
    rw [eval_rec,mul_sub,← mul_assoc (2:ℝ),mul_comm 2 (2*x),mul_assoc (2*x),k,h,← sum]
    rw [pow_succ a (n+1),pow_succ b (n+1),pow_succ a n,pow_succ b n]
    linear_combination (a^n+b^n)*unit

theorem growth (p : 0 ≤ y) (N : ℕ) :
    (1+Real.sqrt y)^N ≤ 2*(T N).eval (1+y) := by
  let u := Real.sqrt (y*(2+y))
  have sq : u^2 = y*(2+y) := Real.sq_sqrt (by positivity)
  have sl : Real.sqrt y ≤ u := Real.sqrt_le_sqrt (by nlinarith)
  have unit : (1+y+u)*(1+y-u) = 1 := by nlinarith
  have lo : 0 < 1+y+u := by unfold u; positivity
  have s : 0 ≤ 1+y-u := nonneg_of_mul_nonneg_right (by rw [unit]; norm_num) lo
  rw [pair_value (a := 1+y+u) (b := 1+y-u) (by ring) unit N]
  exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+Real.sqrt y ≤ 1+y+u) N).trans
    (le_add_of_nonneg_right (pow_nonneg s _))

end Growth.ScalarGrid.Window

end

/-! Exponential decay outside the selected interval and precise normalization at its centre. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

theorem log_lower (p : 0 ≤ x) (q : x ≤ 1) : x/2 ≤ Real.log (1+x) := by
  have v := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+x)⁻¹)
  rw [Real.log_inv] at v
  have b : (1+x)⁻¹ ≤ 1-x/2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem exp_bound (p : 0 ≤ y) (q : y ≤ 1) (N : ℕ) :
    Real.exp (N*Real.sqrt y/2) ≤ 2*(T N).eval (1+y) := by
  apply le_trans _ (growth p N)
  have h := log_lower (Real.sqrt_nonneg y) (Real.sqrt_le_one.mpr q)
  have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)
  rw [← mul_div_assoc] at a
  have e := Real.exp_le_exp.mpr a
  rwa [Real.exp_nat_mul,Real.exp_log (by positivity)] at e

theorem decay (p : 0 ≤ y) (q : y ≤ 1) (N : ℕ) :
    ((T N).eval (1+y))⁻¹ ≤ 2*Real.exp (-(N*Real.sqrt y/2)) := by
  have pos := zero_lt_one.trans_le (below (x := 1+y) (by linarith) N)
  rw [Real.exp_neg, inv_eq_one_div,← div_eq_mul_inv,
    div_le_div_iff₀ pos (Real.exp_pos _),one_mul]
  exact exp_bound p q N

def kernel (N : ℕ) (y : ℝ) : ℝ[X] := C ((T N).eval (1+y))⁻¹ * T N

theorem kernel_degree (N : ℕ) (y : ℝ) : (kernel N y).natDegree ≤ N := by
  unfold kernel
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact degree_T N)

theorem kernel_one (p : 0 ≤ y) (N : ℕ) : (kernel N y).eval (1+y) = 1 := by
  rw [kernel,eval_mul,eval_C]
  exact inv_mul_cancel₀ (zero_lt_one.trans_le (below (by linarith) N)).ne'

theorem coefficient (p : 0 ≤ y) (N h : ℕ) (x : ℝ) :
    |(taylor x (kernel N y)).coeff h| =
    ((T N).eval (1+y))⁻¹ * |(taylor x (T N)).coeff h| := by
  have pos := zero_lt_one.trans_le (below (x := 1+y) (by linarith) N)
  rw [kernel,taylor_mul,taylor_C,coeff_C_mul,abs_mul,abs_of_pos (inv_pos.mpr pos)]

theorem center (p : 0 ≤ y) (N h : ℕ) :
    |(taylor (1+y) (kernel N y)).coeff h| ≤ ((N:ℝ)^2)^h := by
  have pos := zero_lt_one.trans_le (below (x := 1+y) (by linarith) N)
  rw [coefficient p, inv_mul_le_iff₀ pos, mul_comm]
  exact boundary (by linarith) _ _

theorem outside (p : 0 ≤ y) (q : y ≤ 1) (N h : ℕ) {d : ℝ}
    (lo : y ≤ d) (hi : d ≤ 1) :
    |(taylor (1+y-d) (kernel N y)).coeff h| ≤
    2*Real.exp (-(N*Real.sqrt y/2)) * ((N:ℝ)^2)^h := by
  rw [coefficient p]
  exact mul_le_mul (decay p q N) (plateau N h (by linarith) (by linarith))
    (abs_nonneg _) (by positivity)

end Growth.ScalarGrid.Window

end
