/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverRate

/-! Uniform degree and reciprocal scale without an existential parameter. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

def divisorBudget (r A J : ℕ) : ℝ :=
  ((divisors r).card:ℝ)*A*(J+1:ℝ)*(1+Real.log ((A:ℝ)^2))

def linearBound (k L : ℕ) : ℝ := 132488*↑(k*L)

theorem degree_uniform (ap : 0 < A) (h : divisorBudget r A J ≤ k) (L : ℕ) :
    fullDegree r L A J k ≤ linearBound k L := by
  have p : (1:ℝ) ≤ A := by exact_mod_cast ap
  have z := Real.log_nonneg (one_le_pow₀ (n := 2) p)
  have y := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) L)
  have a : 0 ≤ ((divisors r).card:ℝ)*A*L := by positivity
  have b : 0 ≤ ((divisors r).card:ℝ)*A*L*((J:ℝ)+1)*Real.log ((A:ℝ)^2) := by positivity
  unfold fullDegree totalPrice price degreePrice linearBound
  unfold divisorBudget at y
  push_cast
  linarith only [a,b,y]

theorem weight_uniform (kp : 4 ≤ k) (big : 1024 ≤ k*L) :
    (weightAt k L (linearBound k L))⁻¹ ≤ (↑(k*L):ℝ)^11 := by
  let X := (↑(k*L):ℝ)
  have h : (1024:ℝ) ≤ X := by unfold X; exact_mod_cast big
  have p : 1 ≤ X := by linarith only [h]
  have u : 132488 ≤ X^2 := (by norm_num : (132488:ℝ) ≤ 1024^2).trans
    (pow_le_pow_left₀ (by norm_num) h _)
  have a : 132488*X ≤ X^10 := by
    apply (mul_le_mul_of_nonneg_right u (by unfold X;positivity : 0 ≤ X)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ p (by decide)
  have b : X^2 ≤ X^10 := pow_le_pow_right₀ p (by decide)
  have c : 4 * X^10 ≤ X^11 := by
    rw [pow_succ' X 10]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by unfold X; positivity)
  have v : 1 ≤ X^10 := one_le_pow₀ p
  rw [weightAt,inv_inv,linearBound]
  change 1 + X^2 + 132488*X + timePrice k L ≤ X^11
  have t : timePrice k L ≤ X^10 := time_tenth kp big
  linarith only [a,b,c,v,t]

end Growth.ScalarGrid.Multiscale

end

/-! Polynomial estimates for the diagonal inverse and its coefficient norm. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

theorem exp_one_four : Real.exp 1 ≤ 4 := by
  have u : Real.exp (1/2) ≤ 2 := by
    have e := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at e
    exact e
  calc
    Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add];norm_num
    _ ≤ 2*2 := mul_le_mul u u (Real.exp_pos _).le (by norm_num)
    _ = _ := by norm_num

theorem allowance_bound (hx : 1024 ≤ x) (kx : (k:ℝ) ≤ x) (jx : (J:ℝ)+1 ≤ x) :
    allowanceMass k J ≤ x^(3*J) := by
  have pos : 0 ≤ x := by linarith only [hx]
  have u : (1+2*(k:ℝ))*3^3 ≤ x^2 := by nlinarith only [hx,kx]
  rw [allowanceMass,pow_mul 3,← mul_pow,← mul_pow,pow_mul x]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul jx u (by positivity) pos).trans
  exact le_of_eq (by ring)

theorem lift_bound {t : ℝ} (hx : 1024 ≤ x) (jx : (J:ℝ)+1 ≤ x)
    (tp : 0 < t) (b : t⁻¹ ≤ x^11) : liftCost J t ≤ x^(13*J+1) := by
  have p : 0 ≤ x := by linarith only [hx]
  have g : 1 + Real.exp 1 * 2 * Real.exp 1 ≤ x := by
    nlinarith only [hx,exp_one_four,Real.exp_pos 1]
  have e : 4/t ≤ x^12 := by
    rw [div_eq_mul_inv,pow_succ' x 11]
    exact mul_le_mul (by linarith only [hx]) b (by positivity) p
  rw [liftCost,invCost,mul_assoc,← mul_pow,pow_succ' x (13*J),pow_mul]
  apply mul_le_mul jx _ (by positivity) p
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul g e (by positivity) p).trans (le_of_eq (by ring))

end Growth.ScalarGrid.Multiscale

end

/-! One logarithmic margin suffices for invertibility on every grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

def margin (k L A J : ℕ) : Prop :=
  128*(A:ℝ)*(J+1:ℝ)*Real.log (↑(k*L)) ≤ k

theorem margin.jet_le (h : margin k L A J) (ap : 0 < A) (big : 1024 ≤ k*L) :
    J+1 ≤ k := by
  have b : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
  have a : (1:ℝ) ≤ A := by exact_mod_cast ap
  have u : 1 ≤ Real.log (↑(k*L)) := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith only [b] : (0:ℝ) < ↑(k*L))]
    exact exp_one_four.trans (by linarith only [b])
  have j : (J:ℝ)+1 ≤ k :=
    (le_mul_of_one_le_left (by positivity) (by linarith only [a] : 1 ≤ 128*(A:ℝ))).trans
      ((le_mul_of_one_le_right (by positivity) u).trans h)
  exact_mod_cast j

theorem margin.power (h : margin k L A J) (ap : 0 < A) (big : 1024 ≤ k*L) :
    (↑(k*L):ℝ)^(16*J+3) ≤ Real.exp (rate k A) := by
  have b : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
  have p : (1:ℝ) ≤ ↑(k*L) := by linarith only [b]
  apply (pow_le_pow_right₀ p (show 16*J+3 ≤ 16*(J+1) by omega)).trans
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,rate,le_div_iff₀ (by positivity)]
  unfold margin at h
  push_cast at h ⊢
  linarith only [h]

theorem margin.extension (h : margin k L A J) (ap : 0 < A)
    (kp : 4 ≤ k) (lp : 0 < L) (big : 1024 ≤ k*L) :
    allowanceMass k J * liftCost J (weightAt k L (linearBound k L)) * (↑(k*L):ℝ)^2
      ≤ Real.exp (rate k A) := by
  have b : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
  have l : k ≤ k*L := Nat.le_mul_of_pos_right k lp
  have kx : (k:ℝ) ≤ ↑(k*L) := by exact_mod_cast l
  have jx : (J:ℝ)+1 ≤ ↑(k*L) := by exact_mod_cast (h.jet_le ap big).trans l
  have tp : 0 < weightAt k L (linearBound k L) := by
    unfold weightAt linearBound timePrice; positivity
  have small := mul_le_mul (allowance_bound b kx jx)
    (lift_bound b jx tp (weight_uniform kp big)) (TaylorJet.liftCost_pos J tp).le
    (by positivity)
  apply (mul_le_mul_of_nonneg_right small (sq_nonneg _)).trans
  rw [← pow_add,← pow_add,show 3*J+(13*J+1)+2=16*J+3 by omega]
  exact h.power ap big

end Growth.ScalarGrid.Multiscale

end

/-! The logarithmic margin implies the required small column sum. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

theorem exp_two_bound : Real.exp 2 ≤ 16 := by
  calc
    Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add];norm_num
    _ ≤ 4*4 := mul_le_mul exp_one_four exp_one_four (Real.exp_pos _).le (by norm_num)
    _ = _ := by norm_num

theorem grid_reserve (kp : 4 ≤ k) (big : 1024 ≤ k*L) :
    8 * Real.exp 1 * (L:ℝ) * Real.exp 2 ≤ (↑(k*L):ℝ)^2 := by
  have b : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
  have l : (L:ℝ) ≤ ↑(k*L) := by exact_mod_cast Nat.le_mul_of_pos_left L (by omega : 0 < k)
  have e : 8 * Real.exp 1 * Real.exp 2 ≤ ↑(k*L) := by
    have u := mul_le_mul (mul_le_mul_of_nonneg_left exp_one_four (by norm_num : (0:ℝ) ≤ 8))
      exp_two_bound (Real.exp_pos 2).le (by norm_num)
    linarith only [b,u]
  rw [mul_right_comm,sq]
  exact mul_le_mul e l (by positivity) (by positivity)

theorem margin.small (h : margin k L A J) (ap : 0 < A)
    (kp : 4 ≤ k) (lp : 0 < L) (big : 1024 ≤ k*L) :
    Row.error k J A L * liftCost J (weightAt k L (linearBound k L)) ≤ 1/2 := by
  let t := weightAt k L (linearBound k L)
  have tp : 0 < t := by unfold t weightAt linearBound timePrice; positivity
  have v : 0 ≤ allowanceMass k J * liftCost J t :=
    mul_nonneg (by unfold allowanceMass; positivity) (TaylorJet.liftCost_pos J tp).le
  have a := (mul_le_mul_of_nonneg_left (grid_reserve kp big) v).trans
    (h.extension ap kp lp big)
  calc
    Row.error k J A L * liftCost J t =
        (allowanceMass k J * liftCost J t * (8 * Real.exp 1 * L * Real.exp 2)) /
        Real.exp (rate k A) / 2 := by
      rw [Row.error,damped,Real.exp_neg]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_one (Real.exp_pos _)).mpr a) (by norm_num)

end Growth.ScalarGrid.Multiscale

end

/-! An exponential coefficient bound with absolute constant in the exponent. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

theorem base_exp {x y : ℝ} (p : 0 ≤ x) (h : x ≤ y+1) (n : ℕ) :
    x^n ≤ Real.exp (n*y) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ p (h.trans (Real.add_one_le_exp _)) _

theorem mesh_exp (k : ℕ) : gridMass k ≤ Real.exp (8287*(k:ℝ)) := by
  have a := base_exp (x := 3) (y := 2) (by norm_num) (by norm_num) 2070
  have b : (4:ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  have e := mul_le_mul b a (by positivity) (Real.exp_pos _).le
  have u := mul_le_mul (pow_le_pow_left₀ (by positivity) e (2*k))
    (base_exp (x := 2) (y := 1) (by norm_num) (by norm_num) k)
    (by positivity) (by positivity)
  apply u.trans
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem margin.cost (h : margin k L A J) (ap : 0 < A)
    (kp : 4 ≤ k) (lp : 0 < L) (big : 1024 ≤ k*L) :
    Row.totalMass k J L * gridMass k * liftCost J (weightAt k L (linearBound k L)) * 2
      ≤ Real.exp (8300*(↑(k*L):ℝ)) := by
  let t := weightAt k L (linearBound k L)
  have tp : 0 < t := by unfold t weightAt linearBound timePrice; positivity
  have v : 0 ≤ allowanceMass k J * liftCost J t :=
    mul_nonneg (by unfold allowanceMass; positivity) (TaylorJet.liftCost_pos J tp).le
  have a : (2:ℝ) ≤ (↑(k*L):ℝ)^2 := by
    have b : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
    nlinarith only [b]
  have y := (mul_le_mul_of_nonneg_left a v).trans (h.extension ap kp lp big)
  have z := mul_le_mul (base_exp (x := 7) (y := 6) (by norm_num) (by norm_num) (k*L))
    (mesh_exp k) (by unfold gridMass;positivity) (Real.exp_pos _).le
  have l : (k:ℝ) ≤ ↑(k*L) := by exact_mod_cast Nat.le_mul_of_pos_right k lp
  have r : rate k A ≤ (k:ℝ) := by
    have u : (1:ℝ) ≤ ↑A := by exact_mod_cast ap
    exact div_le_self (by positivity) (by linarith only [u])
  calc
    Row.totalMass k J L * gridMass k * liftCost J t * 2 =
        (allowanceMass k J * liftCost J t * 2) * (7^(k*L) * gridMass k) := by
      unfold Row.totalMass; ring
    _ ≤ Real.exp (rate k A) * (Real.exp (↑(k*L)*6) * Real.exp (8287*(k:ℝ))) :=
      mul_le_mul y z (by unfold gridMass; positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [r,l,Nat.cast_nonneg (α := ℝ) (k*L)]

end Growth.ScalarGrid.Multiscale

end
