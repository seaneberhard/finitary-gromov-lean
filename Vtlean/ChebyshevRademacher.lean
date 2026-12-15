import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Algebraic Chebyshev--Rademacher identities

This file contains the generic algebraic part of the Carne--Varopoulos argument.  We use an
unnormalized recursive sum over the endpoints of the length-`n` simple walk on `ℤ`.  Working with
the unnormalized sum keeps the main identity valid over an arbitrary commutative ring:

`rademacherSum n (fun k => T_k) = (2 X)^n`.

Consequently the identity remains valid after evaluating the polynomials in any algebra, including
an algebra of linear endomorphisms.  The file also proves the polynomial factorization

`1 - T_n^2 = (1 - X^2) U_{n-1}^2`,

and gives a small abstract lemma which turns that factorization, self-adjointness, and contraction
of the original operator into contraction of the corresponding Chebyshev operator.  No topology,
operator norm, or spectral theorem is used.
-/

namespace Vtlean

/-- The unnormalized sum of `f` over endpoints of all length-`n` sign sequences.  Equivalently,
each endpoint is counted with its binomial multiplicity. -/
def rademacherSum {A : Type*} [Add A] : ℕ → (ℤ → A) → A
  | 0, f => f 0
  | n + 1, f =>
      rademacherSum n (fun k => f (k + 1)) +
        rademacherSum n (fun k => f (k - 1))

@[simp] theorem rademacherSum_zero {A : Type*} [Add A] (f : ℤ → A) :
    rademacherSum 0 f = f 0 := rfl

@[simp] theorem rademacherSum_succ {A : Type*} [Add A] (n : ℕ) (f : ℤ → A) :
    rademacherSum (n + 1) f =
      rademacherSum n (fun k => f (k + 1)) +
        rademacherSum n (fun k => f (k - 1)) := rfl

/-- The recursive endpoint sum is additive in the function being summed. -/
theorem rademacherSum_add {A : Type*} [AddCommSemigroup A] (n : ℕ) (f g : ℤ → A) :
    rademacherSum n (fun k => f k + g k) =
      rademacherSum n f + rademacherSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [rademacherSum_succ]
      rw [ih, ih]
      ac_rfl

/-- Additive maps commute with the recursive endpoint sum. -/
theorem map_rademacherSum {A B : Type*} [AddMonoid A] [AddMonoid B]
    (F : A →+ B) (n : ℕ) (f : ℤ → A) :
    F (rademacherSum n f) = rademacherSum n (fun k => F (f k)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [rademacherSum_succ, map_add]
      rw [ih, ih]

/-- Left multiplication can be pulled out of the recursive endpoint sum. -/
theorem rademacherSum_mul_left {R : Type*} [Semiring R]
    (a : R) (n : ℕ) (f : ℤ → R) :
    rademacherSum n (fun k => a * f k) = a * rademacherSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [rademacherSum_succ]
      rw [ih, ih, mul_add]

/-- Monotonicity of the endpoint sum for real-valued functions. -/
theorem rademacherSum_mono_real (n : ℕ) {f g : ℤ → ℝ}
    (hfg : ∀ k, f k ≤ g k) :
    rademacherSum n f ≤ rademacherSum n g := by
  induction n generalizing f g with
  | zero => exact hfg 0
  | succ n ih =>
      simp only [rademacherSum_succ]
      exact add_le_add
        (ih (fun k => hfg (k + 1)))
        (ih (fun k => hfg (k - 1)))

/-- Triangle inequality for the recursive endpoint sum. -/
theorem abs_rademacherSum_le (n : ℕ) (f : ℤ → ℝ) :
    |rademacherSum n f| ≤ rademacherSum n (fun k => |f k|) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [rademacherSum_succ]
      exact (abs_add_le _ _).trans (add_le_add (ih _) (ih _))

/-- Exact moment-generating sum for the endpoint of a Rademacher walk. -/
theorem rademacherSum_exp (n : ℕ) (t : ℝ) :
    rademacherSum n (fun k => Real.exp (t * (k : ℝ))) =
      (2 * Real.cosh t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [rademacherSum_succ]
      have hplus :
          rademacherSum n (fun k => Real.exp (t * ((k + 1 : ℤ) : ℝ))) =
            Real.exp t * rademacherSum n (fun k => Real.exp (t * (k : ℝ))) := by
        rw [← rademacherSum_mul_left]
        congr 1
        funext k
        have hk : t * ((k + 1 : ℤ) : ℝ) = t + t * (k : ℝ) := by
          push_cast
          ring
        rw [hk, Real.exp_add]
      have hminus :
          rademacherSum n (fun k => Real.exp (t * ((k - 1 : ℤ) : ℝ))) =
            Real.exp (-t) * rademacherSum n (fun k => Real.exp (t * (k : ℝ))) := by
        rw [← rademacherSum_mul_left]
        congr 1
        funext k
        have hk : t * ((k - 1 : ℤ) : ℝ) = -t + t * (k : ℝ) := by
          push_cast
          ring
        rw [hk, Real.exp_add]
      rw [hplus, hminus, ih, ← add_mul]
      have htwo : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by
        rw [Real.cosh_eq]
        ring
      rw [htwo]
      rw [pow_succ]
      ring

/-- The unnormalized mass of Rademacher endpoints whose absolute value is at least `r`. -/
def rademacherTailMass (n r : ℕ) : ℝ :=
  rademacherSum n fun k => if (r : ℤ) ≤ |k| then 1 else 0

/-- A function supported on tail endpoints and bounded by one has endpoint sum at most the tail
mass in absolute value.  This is the form used after finite propagation kills the lower-index
Chebyshev matrix coefficients. -/
theorem abs_rademacherSum_le_tailMass (n r : ℕ) (f : ℤ → ℝ)
    (hf : ∀ k, |f k| ≤ if (r : ℤ) ≤ |k| then 1 else 0) :
    |rademacherSum n f| ≤ rademacherTailMass n r := by
  exact (abs_rademacherSum_le n f).trans
    (rademacherSum_mono_real n hf)

/-- The pointwise two-sided exponential majorant used in the Chernoff argument. -/
theorem rademacher_tailIndicator_le_exp (r : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    (if (r : ℤ) ≤ |k| then (1 : ℝ) else 0) ≤
      Real.exp (t * ((k : ℝ) - r)) +
        Real.exp (t * (-(k : ℝ) - r)) := by
  by_cases hk : (r : ℤ) ≤ |k|
  · rw [if_pos hk]
    rcases (le_abs.mp hk) with hk | hk
    · have hkr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hone : 1 ≤ Real.exp (t * ((k : ℝ) - r)) :=
        Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hkr))
      exact hone.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hkr : (r : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hk
      have hone : 1 ≤ Real.exp (t * (-(k : ℝ) - r)) :=
        Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hkr))
      exact hone.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  · rw [if_neg hk]
    positivity

/-- Chernoff's bound before optimizing the exponential parameter. -/
theorem rademacherTailMass_le_chernoff
    (n r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rademacherTailMass n r ≤
      2 * (2 : ℝ) ^ n *
        Real.exp (-t * r + (n : ℝ) * t ^ 2 / 2) := by
  have hmajor := rademacherSum_mono_real n
    (fun k => rademacher_tailIndicator_le_exp r ht k)
  have hplus :
      rademacherSum n (fun k => Real.exp (t * ((k : ℝ) - r))) =
        Real.exp (-t * r) * (2 * Real.cosh t) ^ n := by
    calc
      rademacherSum n (fun k => Real.exp (t * ((k : ℝ) - r))) =
          rademacherSum n
            (fun k => Real.exp (-t * r) * Real.exp (t * (k : ℝ))) := by
        congr 1
        funext k
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (-t * r) *
          rademacherSum n (fun k => Real.exp (t * (k : ℝ))) :=
        rademacherSum_mul_left _ _ _
      _ = Real.exp (-t * r) * (2 * Real.cosh t) ^ n := by
        rw [rademacherSum_exp]
  have hminus :
      rademacherSum n (fun k => Real.exp (t * (-(k : ℝ) - r))) =
        Real.exp (-t * r) * (2 * Real.cosh t) ^ n := by
    calc
      rademacherSum n (fun k => Real.exp (t * (-(k : ℝ) - r))) =
          rademacherSum n
            (fun k => Real.exp (-t * r) * Real.exp ((-t) * (k : ℝ))) := by
        congr 1
        funext k
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (-t * r) *
          rademacherSum n (fun k => Real.exp ((-t) * (k : ℝ))) :=
        rademacherSum_mul_left _ _ _
      _ = Real.exp (-t * r) * (2 * Real.cosh (-t)) ^ n := by
        rw [rademacherSum_exp]
      _ = Real.exp (-t * r) * (2 * Real.cosh t) ^ n := by rw [Real.cosh_neg]
  change rademacherTailMass n r ≤
    rademacherSum n (fun k =>
      Real.exp (t * ((k : ℝ) - r)) + Real.exp (t * (-(k : ℝ) - r))) at hmajor
  rw [rademacherSum_add, hplus, hminus] at hmajor
  calc
    rademacherTailMass n r ≤
        2 * Real.exp (-t * r) * (2 * Real.cosh t) ^ n := by
      convert hmajor using 1 <;> ring
    _ ≤ 2 * Real.exp (-t * r) *
        (2 * Real.exp (t ^ 2 / 2)) ^ n := by
      gcongr
      exact Real.cosh_le_exp_half_sq t
    _ = 2 * (2 : ℝ) ^ n *
        Real.exp (-t * r + (n : ℝ) * t ^ 2 / 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      calc
        2 * Real.exp (-t * r) *
              ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (t ^ 2 / 2))) =
            2 * (2 : ℝ) ^ n *
              (Real.exp (-t * r) * Real.exp ((n : ℝ) * (t ^ 2 / 2))) := by ring
        _ = 2 * (2 : ℝ) ^ n *
            Real.exp (-t * r + (n : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- The normalized two-sided Rademacher tail estimate in the exact form used by
Carne--Varopoulos. -/
theorem rademacherTailMass_div_two_pow_le
    (n r : ℕ) (hn : 1 ≤ n) :
    rademacherTailMass n r / (2 : ℝ) ^ n ≤
      2 * Real.exp (-((r : ℝ) ^ 2) / (2 * n)) := by
  let t : ℝ := (r : ℝ) / n
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht : 0 ≤ t := div_nonneg (by positivity) hnR.le
  have h := rademacherTailMass_le_chernoff n r ht
  have hexponent :
      -t * (r : ℝ) + (n : ℝ) * t ^ 2 / 2 =
        -((r : ℝ) ^ 2) / (2 * n) := by
    dsimp [t]
    field_simp
    ring
  rw [hexponent] at h
  apply (div_le_iff₀ (pow_pos (by norm_num) n)).2
  calc
    rademacherTailMass n r ≤
        2 * (2 : ℝ) ^ n *
          Real.exp (-((r : ℝ) ^ 2) / (2 * n)) := h
    _ = (2 * Real.exp (-((r : ℝ) ^ 2) / (2 * n))) * (2 : ℝ) ^ n := by ring

open Polynomial Polynomial.Chebyshev

/-- The two neighboring Chebyshev polynomials add to `2 X T_k`. -/
theorem chebyshev_T_shift_sum {R : Type*} [CommRing R] (k : ℤ) :
    T R (k + 1) + T R (k - 1) = 2 * X * T R k := by
  rw [T_add_one]
  ring

/-- Polynomial form of the Chebyshev--Rademacher identity.  The left side is the sum over all
`2^n` sign sequences, with the Chebyshev index equal to the signed endpoint. -/
theorem rademacherSum_chebyshev_T (R : Type*) [CommRing R] (n : ℕ) :
    rademacherSum n (fun k => T R k) = (2 * X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [rademacherSum_succ, ← rademacherSum_add]
      simp_rw [chebyshev_T_shift_sum]
      rw [rademacherSum_mul_left, ih]
      simp only [pow_succ]
      ring

/-- Evaluation of the polynomial Chebyshev--Rademacher identity in an arbitrary algebra.  This is
the form intended for matrices and linear endomorphisms. -/
theorem rademacherSum_aeval_chebyshev_T
    (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (x : A) (n : ℕ) :
    rademacherSum n (fun k => aeval x (T R k)) = (2 * x) ^ n := by
  calc
    rademacherSum n (fun k => aeval x (T R k)) =
        aeval x (rademacherSum n (fun k => T R k)) :=
      (map_rademacherSum (aeval x).toAddMonoidHom n _).symm
    _ = aeval x ((2 * X) ^ n) := by rw [rademacherSum_chebyshev_T]
    _ = (2 * x) ^ n := by
      simp only [map_pow, map_mul, map_ofNat, aeval_X]

/-- The invariant form of the standard Chebyshev square identity. -/
theorem chebyshev_T_sq_add_one_sub_X_sq_mul_U_sq
    (R : Type*) [CommRing R] (n : ℕ) :
    (T R (n : ℤ)) ^ 2 + (1 - X ^ 2) * (U R ((n : ℤ) - 1)) ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hT :
          T R ((n + 1 : ℕ) : ℤ) =
            X * T R (n : ℤ) - (1 - X ^ 2) * U R ((n : ℤ) - 1) := by
        convert T_eq_X_mul_T_sub_pol_U R ((n : ℤ) - 1) using 1
        all_goals congr 1 <;> push_cast <;> ring
      have hU :
          U R (((n + 1 : ℕ) : ℤ) - 1) =
            X * U R ((n : ℤ) - 1) + T R (n : ℤ) := by
        convert U_eq_X_mul_U_add_T R ((n : ℤ) - 1) using 1
        all_goals congr 1 <;> push_cast <;> ring
      rw [hT, hU]
      calc
        (X * T R (n : ℤ) - (1 - X ^ 2) * U R ((n : ℤ) - 1)) ^ 2 +
              (1 - X ^ 2) *
                (X * U R ((n : ℤ) - 1) + T R (n : ℤ)) ^ 2 =
            (T R (n : ℤ)) ^ 2 +
              (1 - X ^ 2) * (U R ((n : ℤ) - 1)) ^ 2 := by ring
        _ = 1 := ih

/-- The factorized form `1 - T_n^2 = (1 - X^2) U_{n-1}^2`. -/
theorem one_sub_chebyshev_T_sq
    (R : Type*) [CommRing R] (n : ℕ) :
    1 - (T R (n : ℤ)) ^ 2 =
      (1 - X ^ 2) * (U R ((n : ℤ) - 1)) ^ 2 := by
  have h := chebyshev_T_sq_add_one_sub_X_sq_mul_U_sq R n
  calc
    1 - (T R (n : ℤ)) ^ 2 =
        ((T R (n : ℤ)) ^ 2 +
          (1 - X ^ 2) * (U R ((n : ℤ) - 1)) ^ 2) -
            (T R (n : ℤ)) ^ 2 := by rw [h]
    _ = (1 - X ^ 2) * (U R ((n : ℤ) - 1)) ^ 2 := by ring

/-- A symmetrically factorized version of the square identity.  This ordering is useful after
evaluation in a noncommutative algebra: all three factors are still polynomials in the same
element, but the two copies of `U` make the bilinear-form argument immediate. -/
theorem one_sub_chebyshev_T_sq_symmetric_factor
    (R : Type*) [CommRing R] (n : ℕ) :
    1 - (T R (n : ℤ)) ^ 2 =
      U R ((n : ℤ) - 1) * (1 - X ^ 2) * U R ((n : ℤ) - 1) := by
  rw [one_sub_chebyshev_T_sq]
  ring

section BilinearContraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Self-adjointness relative to a not-necessarily-positive bilinear pairing. -/
def IsSelfAdjointFor (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : Module.End ℝ E) : Prop :=
  ∀ x y, B (A x) y = B x (A y)

/-- Every power of a self-adjoint endomorphism is self-adjoint for the same bilinear pairing. -/
theorem isSelfAdjointFor_pow
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : Module.End ℝ E)
    (hP : IsSelfAdjointFor B P) (n : ℕ) :
    IsSelfAdjointFor B (P ^ n) := by
  induction n with
  | zero =>
      intro x y
      simp
  | succ n ih =>
      intro x y
      rw [pow_succ, Module.End.mul_apply]
      calc
        B ((P ^ n) (P x)) y = B (P x) ((P ^ n) y) := ih _ _
        _ = B x (P ((P ^ n) y)) := hP _ _
        _ = B x ((P ^ (n + 1)) y) := by
          rw [pow_succ', Module.End.mul_apply]

/-- Evaluating any real polynomial at a self-adjoint endomorphism again gives a self-adjoint
endomorphism.  This is the algebraic substitute for the self-adjoint functional calculus needed
in the usual analytic presentation of Carne--Varopoulos. -/
theorem isSelfAdjointFor_aeval
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : Module.End ℝ E)
    (hP : IsSelfAdjointFor B P) (p : Polynomial ℝ) :
    IsSelfAdjointFor B (aeval P p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      intro x y
      simp only [map_add, LinearMap.add_apply]
      rw [hp x y, hq x y]
  | monomial n a =>
      intro x y
      have hpow := isSelfAdjointFor_pow B P hP n
      simp only [Polynomial.aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hpow x y]

/-- The Chebyshev square factorization after evaluation at a linear endomorphism. -/
theorem aeval_chebyshev_factorization
    (P : Module.End ℝ E) (n : ℕ) :
    (LinearMap.id : Module.End ℝ E) -
        (aeval P (T ℝ (n : ℤ))).comp (aeval P (T ℝ (n : ℤ))) =
      ((aeval P (U ℝ ((n : ℤ) - 1))).comp
        ((LinearMap.id : Module.End ℝ E) - P.comp P)).comp
          (aeval P (U ℝ ((n : ℤ) - 1))) := by
  have h := congrArg (fun p : Polynomial ℝ => aeval P p)
    (one_sub_chebyshev_T_sq_symmetric_factor ℝ n)
  simpa only [map_sub, map_one, map_mul, map_pow, aeval_X, pow_two,
    Module.End.mul_eq_comp, Module.End.one_eq_id] using h

/-- Purely algebraic contraction transfer.  The factorization hypothesis is exactly

`I - T^2 = U (I - P^2) U`.

It is stated independently of Chebyshev polynomials so it can also be reused for other polynomial
factorizations. -/
theorem contraction_of_selfAdjoint_factorization
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P T' U' : Module.End ℝ E)
    (hP : IsSelfAdjointFor B P)
    (hT : IsSelfAdjointFor B T')
    (hU : IsSelfAdjointFor B U')
    (hPcontract : ∀ x, B (P x) (P x) ≤ B x x)
    (hfactor :
      (LinearMap.id : Module.End ℝ E) - T'.comp T' =
        (U'.comp ((LinearMap.id : Module.End ℝ E) - P.comp P)).comp U') :
    ∀ x, B (T' x) (T' x) ≤ B x x := by
  intro x
  apply sub_nonneg.mp
  let D : Module.End ℝ E := (LinearMap.id : Module.End ℝ E) - P.comp P
  have hfactor_x : x - T' (T' x) = U' (D (U' x)) := by
    have h := LinearMap.congr_fun hfactor x
    simpa [D] using h
  have heq :
      B x x - B (T' x) (T' x) =
        B (U' x) (U' x) - B (P (U' x)) (P (U' x)) := by
    calc
      B x x - B (T' x) (T' x) = B (x - T' (T' x)) x := by
        simp only [map_sub, LinearMap.sub_apply]
        rw [hT (T' x) x]
      _ = B (U' (D (U' x))) x := by
        rw [← hfactor_x]
      _ = B (D (U' x)) (U' x) := hU _ _
      _ = B (U' x - P (P (U' x))) (U' x) := by simp [D]
      _ = B (U' x) (U' x) - B (P (P (U' x))) (U' x) := by
        simp only [map_sub, LinearMap.sub_apply]
      _ = B (U' x) (U' x) - B (P (U' x)) (P (U' x)) := by rw [hP]
  rw [heq]
  exact sub_nonneg.mpr (hPcontract (U' x))

/-- A self-adjoint contraction remains a contraction after applying a Chebyshev polynomial. -/
theorem aeval_chebyshev_T_contracts
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : Module.End ℝ E)
    (hP : IsSelfAdjointFor B P)
    (hPcontract : ∀ x, B (P x) (P x) ≤ B x x)
    (n : ℕ) (x : E) :
    B (aeval P (T ℝ (n : ℤ)) x) (aeval P (T ℝ (n : ℤ)) x) ≤ B x x := by
  apply contraction_of_selfAdjoint_factorization B P
    (aeval P (T ℝ (n : ℤ))) (aeval P (U ℝ ((n : ℤ) - 1)))
  · exact hP
  · exact isSelfAdjointFor_aeval B P hP _
  · exact isSelfAdjointFor_aeval B P hP _
  · exact hPcontract
  · exact aeval_chebyshev_factorization P n

end BilinearContraction

end Vtlean
