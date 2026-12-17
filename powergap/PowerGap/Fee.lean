/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- The product and width estimates continue the dimension-cost method
in Anish Gupta's GrowthGap.SolvableCost (Apache-2.0). -/
module
public import PowerGap.MatrixOrder

/-! A superadditive budget under multiplication of degrees.
The small values pay for the exact projective exceptions.
Above seven the budget is the integer part of four times
the base-two logarithm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical
open scoped commutatorElement

def deg (n : ℕ) :=
  if n < 2 then 0 else if n = 2 then 3 else if n = 3 then 5 else
  if n < 8 then 8 else Nat.log 2 (n^4)

def fee (n : ℕ) := deg n + 3

variable {a b d n t h k r p : ℕ}

theorem large_deg (eight : 8 ≤ n) : deg n = Nat.log 2 (n^4) := by
  unfold deg
  split_ifs <;> omega

theorem small_deg (seven : n < 8) :
    deg n = if n < 2 then 0 else if n = 2 then 3 else if n = 3 then 5 else 8 := by
  simp only [deg,seven,↓reduceIte]

theorem deg_bound (n : ℕ) : deg n ≤ Nat.log 2 (n^4) := by
  rcases lt_or_ge n 8 with small|large
  · interval_cases n <;> decide
  exact (large_deg large).le

theorem deg_mono (le : a ≤ b) : deg a ≤ deg b := by
  rcases lt_or_ge b 8 with small|large
  · rw [small_deg (le.trans_lt small),small_deg small]
    split_ifs <;> omega
  rw [large_deg large]
  exact (deg_bound a).trans (Nat.log_mono_right (Nat.pow_le_pow_left le 4))

theorem fee_mono (le : a ≤ b) : fee a ≤ fee b :=
  Nat.add_le_add_right (deg_mono le) _

theorem deg_pair (ap : 0 < a) (bp : 0 < b) (le : a*b ≤ n) :
    deg a + deg b ≤ deg n := by
  by_cases one : a = 1
  · subst a
    rw [one_mul] at le
    rw [show deg 1 = 0 by decide,zero_add]
    exact deg_mono le
  by_cases unit : b = 1
  · subst b
    rw [mul_one] at le
    rw [show deg 1 = 0 by decide,add_zero]
    exact deg_mono le
  rcases lt_or_ge n 8 with small|large
  · have ta : 2 ≤ a := by omega
    have tb : 2 ≤ b := by omega
    have sa : a ≤ 3 := by nlinarith
    have sb : b ≤ 3 := by nlinarith
    have lo : 4 ≤ n := by nlinarith
    rw [small_deg (by omega : a < 8),small_deg (by omega : b < 8),small_deg small]
    have ne : a ≠ 3 ∨ b ≠ 3 := by
      by_contra! e
      rw [e.1,e.2] at le
      omega
    split_ifs <;> omega
  rw [large_deg large]
  refine (Nat.add_le_add (deg_bound a) (deg_bound b)).trans (log_pair (by positivity)
    (by positivity) ?_)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left le _

theorem fee_double (two : 2 ≤ n) (le : 2*k ≤ n) : fee k + 2 ≤ fee n := by
  have lo : 3 ≤ deg n := (show 3 ≤ deg 2 by decide).trans (deg_mono two)
  unfold fee
  cases k.eq_zero_or_pos with
  | inl z =>
    rw [z,show deg 0 = 0 by decide]
    omega
  | inr pos =>
    have a := deg_pair (by decide : 0 < 2) pos le
    rw [show deg 2 = 3 by decide] at a
    omega

theorem wide_fee (eight : 8 ≤ h) (rp : 0 < r) (le : 2*r ≤ h) :
    fee r + 1 ≤ deg h := by
  rw [large_deg eight]
  have t := log_pair (by decide : 0 < 2^4) (show 0 < r^4 by positivity)
    (show 2^4*r^4 ≤ h^4 from (mul_pow 2 r 4).ge.trans (Nat.pow_le_pow_left le 4))
  rw [show Nat.log 2 (2^4) = 4 by decide] at t
  have b := deg_bound r
  unfold fee
  omega

theorem orbit_degree (four : 4 ≤ t) (pos : 0 < r) (sz : 2^r ≤ t) : fee r + 1 ≤ deg t := by
  by_cases small : r ≤ 2
  · have l := fee_mono small
    have b := deg_mono four
    rw [show fee 2 = 6 by decide] at l
    rw [show deg 4 = 8 by decide] at b
    omega
  have large : 8 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 ≤ r)).trans sz
  apply wide_fee large pos
  have x : 2*r ≤ 2^r := by
    have a := Nat.lt_two_pow_self (n := r-1)
    have b : r ≤ 2^(r-1) := by omega
    rw [show 2^r = 2 * 2^(r-1) by conv_lhs => rw [show r = r-1+1 by omega,pow_succ']]
    exact Nat.mul_le_mul_left _ b
  exact x.trans sz

theorem projective_large (hp : p.Prime) (rp : 0 < r) (eight : 8 ≤ h)
    (sq : p^r ≤ h^2) : r < h ∧ fee r + 1 ≤ deg h := by
  have low := (Nat.pow_le_pow_left hp.two_le r).trans sq
  by_cases far : 2*r ≤ h
  · exact ⟨by omega,wide_fee eight rp far⟩
  have few : r < 8 := by
    by_contra! bad
    have z := (quadratic_vs_power bad).trans low
    push Not at far
    nlinarith
  exact ⟨by omega,(Nat.add_le_add_right (fee_mono (by omega : r ≤ 7)) 1).trans
    ((show fee 7+1 ≤ deg 8 by decide).trans (deg_mono eight))⟩

theorem matrixWeight23 : weight (matrixOrder 2 3) = 5 := by
  rw [show matrixOrder 2 3 = 2*(2*(7*6)) by decide,
    weight_mul (by decide) (by decide),weight_mul (by decide) (by decide),
    weight_mul (by decide) (by decide),weight_of_prime (by decide : Nat.Prime 2),
    weight_of_prime (by decide : Nat.Prime 7),← matrixOrder22,matrixWeight22]

def pays (p r h : ℕ) :=
  0 < matrixOrder p r ∧ weight (matrixOrder p r) ≤ deg h - 1 + (deg h - 1)/2

theorem pays_mono (le : a ≤ b) (t : pays p r a) : pays p r b := by
  have := deg_mono le
  exact ⟨t.1,t.2.trans (by omega)⟩

theorem pays21 : pays 2 1 2 := by
  unfold pays
  rw [show matrixOrder 2 1 = 1 by decide,weight,Nat.primeFactorsList_one]
  decide

theorem pays22 : pays 2 2 2 := by
  unfold pays
  rw [matrixWeight22,matrixOrder22]
  decide

theorem pays23 : pays 2 3 4 := by
  unfold pays
  rw [matrixWeight23,show matrixOrder 2 3 = 168 by decide]
  decide

theorem pays24 : pays 2 4 4 := by
  unfold pays
  rw [matrixWeight24,matrixOrder24]
  decide

theorem pays32 : pays 3 2 3 := by
  unfold pays
  rw [matrixWeight32,matrixOrder32]
  decide

/-- Either the smaller linear representation fits the induction
budget, or its order alone gives the desired bound. -/
theorem projective_degree (hp : p.Prime) (rp : 0 < r) (two : 2 ≤ h)
    (sq : p^r ≤ h^2) (dvd : h ∣ p^r) :
    r < h ∧ fee r + 1 ≤ deg h ∨ pays p r h := by
  by_cases big : 8 ≤ h
  · exact .inl (projective_large hp rp big sq)
  obtain ⟨j,le,hj⟩ := (Nat.dvd_prime_pow hp).mp dvd
  subst h
  have sj : j < 3 := by
    by_contra! bad
    exact big ((Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos bad))
  have gj : j ≠ 0 := by
    intro e
    rw [e,pow_zero] at two
    omega
  have rj : r ≤ j*2 := by
    rw [← pow_mul] at sq
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp sq
  rcases (show j = 1 ∨ j = 2 by omega) with e|e
  · subst j
    rw [pow_one] at two ⊢
    rcases (show r = 1 ∨ r = 2 by omega) with t|t
    · subst r
      rcases eq_or_lt_of_le two with x|x
      · rw [← x]; exact .inr pays21
      exact .inl ⟨by omega,(show fee 1 + 1 ≤ deg 3 by decide).trans (deg_mono x)⟩
    subst r
    by_cases wide : 4 ≤ p
    · exact .inl ⟨by omega,(show fee 2 + 1 ≤ deg 4 by decide).trans (deg_mono wide)⟩
    rcases (show p = 2 ∨ p = 3 by omega) with u|u
    · rw [u]; exact .inr pays22
    rw [u]; exact .inr pays32
  subst j
  have e : p = 2 := by
    by_contra bad
    exact big ((by decide : 8 ≤ 3^2).trans
      (Nat.pow_le_pow_left (by have := hp.two_le; omega : 3 ≤ p) 2))
  rw [e,show (2:ℕ)^2 = 4 by decide]
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with u|u|u
  · rw [u]; exact .inr (pays_mono (by decide) pays22)
  · rw [u]; exact .inr pays23
  rw [u]; exact .inr pays24

end BGT.Gap.Power.Length
