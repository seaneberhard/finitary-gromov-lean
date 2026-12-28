/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopInclusion

/-! Weighted norms of finite power series, with an optional charge for the remainder. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

def take (J : ℕ) (a : ℕ → R) := ∑ h ∈ range (J+1), a h
def low (J : ℕ) (r : ℝ) (a : ℕ → R) := ∑ h ∈ range (J+1), ‖a h‖ * r^h
def high (J : ℕ) (r : ℝ) := if 1 ≤ r then r^(J+1) else 0
def fee (J : ℕ) (r : ℝ) (a : ℕ → R) (x : R) := low J r a + ‖x-take J a‖ * high J r

theorem high_pos (J : ℕ) (r : ℝ) : 0 ≤ high J r := by
  unfold high
  split <;> positivity

theorem low_pos (J : ℕ) (p : 0 ≤ r) (a : ℕ → R) : 0 ≤ low J r a :=
  sum_nonneg fun _ _ => by positivity

theorem fee_pos (J : ℕ) (p : 0 ≤ r) (a : ℕ → R) (x : R) : 0 ≤ fee J r a x :=
  add_nonneg (low_pos J p a) (mul_nonneg (norm_nonneg _) (high_pos J r))

theorem take_le (J : ℕ) (u : 1 ≤ r) (a : ℕ → R) : ‖take J a‖ ≤ low J r a := by
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ u)

theorem actual_le (J : ℕ) (u : 1 ≤ r) (a : ℕ → R) (x : R) : ‖x‖ ≤ fee J r a x := by
  have e : 1 ≤ high J r := by rw [high,ite_eq_left u]; exact one_le_pow₀ u
  calc
    ‖x‖ = ‖take J a + (x-take J a)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (take_le J u a)
      (le_mul_of_one_le_right (norm_nonneg _) e))

theorem take_zero (J : ℕ) : take J (0 : ℕ → R) = 0 := by simp [take]

theorem fee_zero (J : ℕ) (r : ℝ) (x : R) : fee J r 0 x = ‖x‖ * high J r := by
  simp [fee,low,take_zero]

theorem fee_add (J : ℕ) (p : 0 ≤ r) (a b : ℕ → R) (x y : R) :
    fee J r (a+b) (x+y) ≤ fee J r a x + fee J r b y := by
  have f : low J r (a+b) ≤ low J r a + low J r b := by
    rw [low,low,low,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have t : take J (a+b) = take J a + take J b := by simp [take,sum_add_distrib]
  rw [fee,fee,fee,t,add_sub_add_comm,add_add_add_comm (low J r a),← add_mul]
  exact add_le_add f (mul_le_mul_of_nonneg_right (norm_add_le _ _) (high_pos J r))

end Growth.ScalarGrid.Truncation

end

/-! Single terms and sums in the weighted norm, including terms above the cutoff. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

theorem fee_sum {ι : Type} (J : ℕ) (p : 0 ≤ r) (s : Finset ι)
    (a : ι → ℕ → R) (x : ι → R) :
    fee J r (fun n => ∑ j ∈ s, a j n) (∑ j ∈ s, x j) ≤ ∑ j ∈ s, fee J r (a j) (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change fee J r 0 (0:R) ≤ 0
    rw [fee_zero,norm_zero,zero_mul]
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (fee_add J p (a i) (fun n => ∑ j ∈ s, a j n) _ _).trans
      (add_le_add_right ih _)

def pin (m : ℕ) (x : R) (h : ℕ) := if m = h then x else 0

theorem take_pin (J m : ℕ) (x : R) :
    take J (pin m x) = if m ≤ J then x else 0 := by
  unfold take pin
  rw [sum_ite_eq _ _ (fun _ => x)]
  simp only [mem_range,Nat.lt_succ_iff]

theorem low_pin (J m : ℕ) (r : ℝ) (x : R) :
    low J r (pin m x) = if m ≤ J then ‖x‖*r^m else 0 := by
  simp only [low,pin,apply_ite norm,norm_zero,ite_mul,zero_mul]
  rw [sum_ite_eq]
  simp only [mem_range,Nat.lt_succ_iff]

theorem fee_pin (J m : ℕ) (p : 0 ≤ r) (x : R) :
    fee J r (pin m x) x ≤ ‖x‖*r^m := by
  rw [fee,take_pin,low_pin]
  split
  · rw [sub_self,norm_zero,zero_mul,add_zero]
  · rename_i h
    rw [zero_add,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold high
    split
    · rename_i a
      exact pow_le_pow_right₀ a (by omega)
    · positivity

theorem fee_constant (J : ℕ) (r : ℝ) (x : R) : fee J r (pin 0 x) x = ‖x‖ := by
  simp [fee,take_pin,low_pin]

end Growth.ScalarGrid.Truncation

end

/-! A weighted product estimate for truncated series over noncommutative rings. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

def convolution (J : ℕ) (a b : ℕ → R) (h : ℕ) :=
  ∑ i ∈ range (J+1), ∑ j ∈ range (J+1), pin (i+j) (a i*b j) h

theorem fee_low_product (J : ℕ) (p : 0 ≤ r) (a b : ℕ → R) :
    fee J r (convolution J a b) (take J a * take J b) ≤ low J r a * low J r b := by
  unfold take low
  rw [sum_mul,sum_mul]
  simp_rw [mul_sum]
  apply (fee_sum J p (range (J+1))
    (fun i h => ∑ j ∈ range (J+1), pin (i+j) (a i*b j) h)
    (fun i => ∑ j ∈ range (J+1), a i*b j)).trans
  apply sum_le_sum
  intro i _
  apply (fee_sum J p (range (J+1))
    (fun j => pin (i+j) (a i*b j)) (fun j => a i*b j)).trans
  apply sum_le_sum
  intro j _
  apply (fee_pin _ _ p _).trans
  rw [pow_add,mul_mul_mul_comm ‖a i‖]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)

theorem fee_left_error (J : ℕ) (r : ℝ) (b : ℕ → R) (x y : R) :
    fee J r 0 (x*y) ≤ (‖x‖ * high J r) * fee J r b y := by
  rw [fee_zero]
  by_cases u : 1 ≤ r
  · rw [mul_right_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (actual_le J u b y) (norm_nonneg _))) (high_pos J r)
  simp only [high,ite_eq_right u,mul_zero,zero_mul,le_refl]

theorem fee_right_error (J : ℕ) (a : ℕ → R) (y : R) (r : ℝ) :
    fee J r 0 (take J a*y) ≤ low J r a * (‖y‖ * high J r) := by
  rw [fee_zero]
  by_cases u : 1 ≤ r
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (take_le J u a) (norm_nonneg _))) (high_pos J r)
  simp only [high,ite_eq_right u,mul_zero,le_refl]

theorem fee_product (J : ℕ) (p : 0 ≤ r) (a b : ℕ → R) (x y : R) :
    fee J r (convolution J a b) (x*y) ≤ fee J r a x * fee J r b y := by
  have u := (fee_add J p (convolution J a b) 0 (take J a * take J b)
    (take J a * (y-take J b))).trans (add_le_add (fee_low_product J p a b)
      (fee_right_error J a (y-take J b) r))
  rw [add_zero,← mul_add,add_sub_cancel,← mul_add] at u
  have v := (fee_add J p (convolution J a b) 0 (take J a * y)
    ((x-take J a)*y)).trans (add_le_add u (fee_left_error J r b (x-take J a) y))
  rw [add_zero,← add_mul,add_sub_cancel] at v
  exact v.trans (le_of_eq (by unfold fee;ring))

end Growth.ScalarGrid.Truncation

end

/-! Weighted estimates under additive maps, scalar multiplication and powers. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

variable {S : Type} [NormedRing S] {C : ℝ}

theorem fee_map (J : ℕ) (p : 0 ≤ r) (f : R →+ S)
    (v : ∀ x, ‖f x‖ ≤ C*‖x‖) (a : ℕ → R) (x : R) :
    fee J r (fun n => f (a n)) (f x) ≤ C * fee J r a x := by
  have g : low J r (fun n => f (a n)) ≤ C * low J r a := by
    unfold low
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (v _) (by positivity)
  have e : take J (fun n => f (a n)) = f (take J a) := (map_sum f a _).symm
  rw [fee,fee,mul_add,e,← map_sub,← mul_assoc]
  exact add_le_add g (mul_le_mul_of_nonneg_right (v _) (high_pos J r))

theorem fee_scale (J : ℕ) (p : 0 ≤ r) (c : R) (a : ℕ → R) (x : R) :
    fee J r (fun n => c*a n) (c*x) ≤ ‖c‖ * fee J r a x := by
  let f : R →+ R := { toFun := fun y => c*y, map_zero' := mul_zero _, map_add' := mul_add _ }
  exact fee_map J p f (fun y => norm_mul_le c y) a x

def seriesPow (J : ℕ) (a : ℕ → R) : ℕ → ℕ → R
  | 0 => pin 0 1
  | n+1 => convolution J (seriesPow J a n) a

theorem fee_pow [NormOneClass R] (J : ℕ) (p : 0 ≤ r) (a : ℕ → R) (x : R) (m : ℕ) :
    fee J r (seriesPow J a m) (x^m) ≤ (fee J r a x)^m := by
  induction m with
  | zero => rw [seriesPow,pow_zero,pow_zero,fee_constant,norm_one]
  | succ m ih =>
    rw [seriesPow,pow_succ,pow_succ]
    exact (fee_product _ p _ _ _ _).trans (mul_le_mul_of_nonneg_right ih (fee_pos _ p _ _))

end Growth.ScalarGrid.Truncation

end

/-! The inverse expansion and the exact remainder at each cutoff. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

def inverseTerms (V W : R) := fun i : ℕ => W * (1-V*W)^i
variable {V W Y : R}

theorem inverse_step (h : Y*V = 1) (W : R) : Y-W = Y*(1-V*W) := by
  rw [mul_sub,mul_one,← mul_assoc,h,one_mul]

theorem inverse_remainder (h : Y*V = 1) (W : R) (J : ℕ) :
    Y-take J (inverseTerms V W) = Y * (1-V*W)^(J+1) := by
  induction J with
  | zero =>
    rw [take,sum_range_one,inverseTerms,pow_zero,mul_one,pow_one,inverse_step h]
  | succ J ih =>
    have t : take (J+1) (inverseTerms V W) = take J (inverseTerms V W) + inverseTerms V W (J+1) :=
      sum_range_succ _ _
    rw [t,← sub_sub]
    rw [ih,inverseTerms,← sub_mul,inverse_step h,mul_assoc,← pow_succ']

theorem inverse_short (h : Y*V = 1) (w : ‖W‖ ≤ 1) (q : ‖1-V*W‖ ≤ 1/2) :
    ‖Y‖ ≤ 2 := by
  have a := norm_sub_norm_le Y W
  rw [inverse_step h] at a
  have e := a.trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left q (norm_nonneg Y)))
  linarith only [w,e]

theorem half_cost (J : ℕ) :
    (∑ i ∈ range (J+1), (1/2:ℝ)^i) + 2*(1/2:ℝ)^(J+1) = 2 := by
  have e := geom_sum_mul (1/2:ℝ) (J+1)
  linarith only [e]

theorem inverse_low [NormOneClass R] (J : ℕ) (p : 0 ≤ r)
    (w : ‖W‖ ≤ 1) (q : ‖1-V*W‖*r ≤ 1/2) :
    low J r (inverseTerms V W) ≤ ∑ i ∈ range (J+1), (1/2:ℝ)^i := by
  apply sum_le_sum
  intro i _
  have y := (norm_mul_le W ((1-V*W)^i)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) w).trans (norm_pow_le _ _))
  apply (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ r^i)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) q _

end Growth.ScalarGrid.Truncation

end
