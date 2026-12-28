/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetBridgeRec

/-! Submultiplicative estimates for coefficient norms and for substitution into a jet. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

structure Bounded (f : ℝ[X] → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ f p
  add : ∀ p q, f (p+q) ≤ f p + f q
  mul : ∀ p q, f (p*q) ≤ f p * f q
  const : ∀ x : ℝ, f (C x) ≤ |x|

variable {f : ℝ[X] → ℝ}

theorem Bounded.zero (b : Bounded f) : f 0 = 0 :=
  le_antisymm (by simpa using b.const 0) (b.nonneg 0)

theorem Bounded.one (b : Bounded f) : f 1 ≤ 1 := by simpa using b.const 1

theorem Bounded.sub (b : Bounded f) (P Q : ℝ[X]) : f (P-Q) ≤ f P + f Q := by
  rw [sub_eq_add_neg]
  apply (b.add _ _).trans
  have n := b.mul (C (-1)) Q
  rw [map_neg,map_one,neg_one_mul] at n
  have l : f (-1) ≤ 1 := by simpa using b.const (-1)
  exact add_le_add_right (n.trans (mul_le_of_le_one_left (b.nonneg _) l)) _

theorem Bounded.pow (b : Bounded f) (P : ℝ[X]) (n : ℕ) : f (P^n) ≤ f P ^ n := by
  induction n with
  | zero => simpa using b.one
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (b.mul _ _).trans (mul_le_mul_of_nonneg_right ih (b.nonneg _))

theorem Bounded.sum (b : Bounded f) (s : Finset ℕ) (P : ℕ → ℝ[X]) :
    f (∑ j ∈ s, P j) ≤ ∑ j ∈ s, f (P j) := by
  induction s using Finset.induction_on with
  | empty => simp [b.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (b.add _ _).trans (add_le_add_right ih _)

theorem Bounded.recurrence (b : Bounded f) (small : f X ≤ 3) (n : ℕ) :
    f (T n) ≤ 7^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [T,pow_zero] using b.one
  | one => simpa only [T,pow_one] using small.trans (by norm_num : (3:ℝ) ≤ 7)
  | more n a c =>
    have two : f 2 ≤ 2 := by
      have hc : C (2:ℝ) = (2:ℝ[X]) := by norm_num [map_ofNat]
      simpa only [hc,abs_of_pos (by norm_num : (0:ℝ)<2)] using b.const 2
    have d : f (2*X) ≤ 6 := (b.mul _ _).trans
      ((mul_le_mul two small (b.nonneg _) (by norm_num)).trans (by norm_num))
    rw [recT]
    apply (b.sub _ _).trans
    apply (add_le_add ((b.mul _ _).trans (mul_le_mul d c (b.nonneg _) (by norm_num))) a).trans
    rw [pow_succ _ (n+1),pow_succ _ n]
    nlinarith only [show (0:ℝ) ≤ 7^n by positivity]

theorem Bounded.global (b : Bounded f) (small : f X ≤ 3) (p : 0 ≤ y) (N : ℕ) :
    f (kernel N y) ≤ 7^N := by
  unfold kernel
  apply (b.mul _ _).trans
  have w := below (x := 1+y) (by linarith) N
  have norm := b.const ((T N).eval (1+y))⁻¹
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans w))] at norm
  exact (mul_le_of_le_one_left (b.nonneg _) (norm.trans (inv_le_one_of_one_le₀ w))).trans
    (b.recurrence small N)

end Growth.ScalarGrid.Window

end

/-! A geometric sum bound after substituting a small perturbation into a Taylor series. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Window

open Polynomial
variable {N n j h : ℕ} {x y : ℝ}

variable {f : ℝ[X] → ℝ}

theorem geom (s : Finset ℕ) : ∑ j ∈ s, (1/2:ℝ)^j ≤ 2 := by
  have all : s ⊆ range (s.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg all (fun _ _ _ => by positivity)).trans
  have h := geom_sum_mul (1/2:ℝ) (s.sup id + 1)
  linarith only [h, show 0 ≤ (1/2:ℝ)^(s.sup id+1) by positivity]

theorem Bounded.translation (b : Bounded f) (P : ℝ[X]) (x : ℝ) :
    f P ≤ ∑ j ∈ (taylor x P).support, |(taylor x P).coeff j| * (f (X-C x))^j := by
  have d := sum_taylor_eq P x
  rw [Polynomial.sum_def] at d
  conv_lhs => rw [← d]
  apply (b.sum _ _).trans
  exact sum_le_sum fun j _ => (b.mul _ _).trans (mul_le_mul (b.const _) (b.pow _ _)
    (b.nonneg _) (abs_nonneg _))

theorem Bounded.series (b : Bounded f) (P : ℝ[X]) {M v : ℝ} (mp : 0 ≤ M) (vp : 0 ≤ v)
    (coeffs : ∀ j : ℕ, |(taylor x P).coeff j| ≤ M*v^j)
    (small : v*f (X-C x) ≤ 1/2) :
    f P ≤ M*2 := by
  apply (b.translation P x).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (geom (taylor x P).support) mp)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply (mul_le_mul_of_nonneg_right (coeffs j) (pow_nonneg (b.nonneg _) _)).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg vp (b.nonneg _)) small _) mp

theorem Bounded.at_center (b : Bounded f) (p : 0 ≤ y)
    (small : (N:ℝ)^2*f (X-C (1+y)) ≤ 1/2) : f (kernel N y) ≤ 2 := by
  have h := b.series (kernel N y) zero_le_one (sq_nonneg _) (fun j => by
    rw [one_mul]
    exact center p N j) small
  simpa only [one_mul] using h

theorem Bounded.far (b : Bounded f) (p : 0 ≤ y) (q : y ≤ 1) {d : ℝ}
    (lo : y ≤ d) (hi : d ≤ 1)
    (small : (N:ℝ)^2*f (X-C (1+y-d)) ≤ 1/2) :
    f (kernel N y) ≤ 4*Real.exp (-(N*Real.sqrt y/2)) := by
  apply (b.series _ _ (sq_nonneg _) (fun j => outside p q N j lo hi) small).trans
  · exact le_of_eq (by ring)
  · positivity

end Growth.ScalarGrid.Window

end
