/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- Adapted from Anish Gupta’s GrowthGap.SolvableCost and GrowthGap.SolvableLayers
(revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5, Apache-2.0).
The dimensional induction and its numerical budgets have been modified. -/
module
public import GrowthGap.SolvableLinear

/-! A dimension budget for finite soluble linear actions. At a projective
step the index h divides the size of the elementary abelian group.
This eliminates the borderline cases at ranks three and five. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical

def fee (n : ℕ) := 9 * Nat.log 2 n + 3

variable {a b d n t h k r p : ℕ}

theorem fee_mono (ab : a ≤ b) : fee a ≤ fee b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.log_mono_right ab)) _

theorem fee_double (two : 2 ≤ n) (le : 2*k ≤ n) : fee k + 9 ≤ fee n := by
  cases k.eq_zero_or_pos with
  | inl z =>
    subst k
    exact (by decide : fee 0 + 9 ≤ fee 2).trans (fee_mono two)
  | inr pos =>
    have t := log_pair (by decide : 0 < 2) pos le
    rw [show Nat.log 2 2 = 1 by decide] at t
    unfold fee
    omega

theorem orbit_fee (bpos : 0 < b) (rpos : 0 < r) (dpos : 0 < d)
    (rt : 2^r ≤ t) (size : b*t*d ≤ n) :
    fee b + fee r + 1 + fee d + 2 ≤ fee n := by
  have tpos : 0 < t := (by positivity : 0 < 2^r).trans_le rt
  have x := log_pair bpos tpos le_rfl
  have y := log_pair (Nat.mul_pos bpos tpos) dpos size
  have u := Nat.le_log_of_pow_le (by decide : 1 < 2) rt
  have v := Nat.log_lt_self 2 rpos.ne'
  unfold fee
  omega

theorem projective_fee {p r t h : ℕ} (hp : p.Prime) (rp : 0 < r) (two : 2 ≤ h)
    (power : t = p^r) (sq : t ≤ h^2) (dvd : h ∣ t) :
    Nat.log 2 r < Nat.log 2 h ∨ t^r ≤ 2^(9*Nat.log 2 h-2) := by
  have low : 2^r ≤ t := (Nat.pow_le_pow_left hp.two_le _).trans_eq power.symm
  by_cases far : 2*r ≤ h
  · left
    have a := log_pair (by decide : 0 < 2) rp far
    rw [show Nat.log 2 2 = 1 by decide] at a
    omega
  have few : r < 8 := by
    by_contra! bad
    have z := (quadratic_vs_power bad).trans (low.trans sq)
    push Not at far
    nlinarith
  by_cases small : r ≤ 2
  · by_cases wide : 4 ≤ h
    · omega
    right
    have b := Nat.log_mono_right (b := 2) two
    rw [show Nat.log 2 2 = 1 by decide] at b
    have nine := sq.trans ((Nat.pow_le_pow_left (by omega : h ≤ 3) 2).trans (by decide : 3^2 ≤ 9))
    exact (Nat.pow_le_pow_left nine r).trans ((Nat.pow_le_pow_right (by decide : 0 < 9) small).trans
      ((by decide : 9^2 ≤ 2^7).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  by_cases wide : 8 ≤ h
  · left
    have a := Nat.log_mono_right (b := 2) wide
    rw [show Nat.log 2 8 = 3 by decide] at a
    exact lt_of_lt_of_le (Nat.log_lt_of_lt_pow rp.ne' few) a
  by_cases tiny : r = 3
  · subst r
    by_cases large : 4 ≤ h
    · left
      exact lt_of_lt_of_le (by decide : Nat.log 2 3 < Nat.log 2 4) (Nat.log_mono_right large)
    have three : h = 3 := by
      have z := low.trans sq
      nlinarith
    subst h
    rcases eq_or_lt_of_le hp.two_le with e|e
    · rw [power,← e] at dvd
      exact (by decide : ¬ (3:ℕ) ∣ 2^3) dvd |>.elim
    have z := (Nat.pow_le_pow_left e 3).trans (power.ge.trans sq)
    exact ((by decide : ¬(3:ℕ)^3 ≤ 3^2) z).elim
  have bound : t ≤ 49 := sq.trans (Nat.pow_le_pow_left (by omega : h ≤ 7) 2)
  have four : 4 ≤ r := by omega
  have eq : p = 2 := by
    by_contra n
    have high := (Nat.pow_le_pow_left (show 3 ≤ p by have := hp.two_le; omega) 4).trans
      ((Nat.pow_le_pow_right hp.pos four).trans (power.ge.trans bound))
    omega
  subst p
  rw [power] at dvd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp dvd
  have js : j < 3 := by
    by_contra! e
    have z := (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans_eq hj.symm
    omega
  have hh : h ≤ 4 := hj.le.trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 2))
  have z := low.trans (sq.trans (Nat.pow_le_pow_left hh 2))
  have rf : r = 4 := by
    by_contra bad
    have z' := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ r)).trans z
    omega
  subst r
  have hf : h = 4 := by have w := low.trans sq; nlinarith
  rw [hf,power]
  exact .inr (by decide)

theorem room_action {i : ℕ} (pos : 0 < d) (two : 2 ≤ h) (le : h*d ≤ n)
    (small : i + 3 ≤ 9*Nat.log 2 h) : i+1+fee d+2 ≤ fee n := by
  have t := log_pair (by omega : 0 < h) pos le
  unfold fee
  omega

variable {G F : Type} [Group G] [Group F] {i : ℕ}

theorem length_lt (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (sz : Nat.card G < 2^(i+1)) : Subgroup.derivedSeries G i ≤ ⊥ := by
  by_contra bad
  have low (j : ℕ) (ne : Subgroup.derivedSeries G j ≠ ⊥) :
      2^j * Nat.card (Subgroup.derivedSeries G j) ≤ Nat.card G := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t : Subgroup.derivedSeries G j ≠ ⊥ := fun e => ne (le_bot_iff.mp
        ((Subgroup.derivedSeries_antitone G (Nat.le_succ j)).trans e.le))
      have lt := Group.IsSolvable.commutator_lt_of_ne_bot t
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (double_of_lt lt)).trans (ih t)
  have ne : Subgroup.derivedSeries G i ≠ ⊥ := fun e => bad e.le
  have h := (one_lt_card_iff_ne_bot _).mpr ne
  have enough : 2^(i+1) ≤ Nat.card G := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ h).trans (low i ne)
  exact (not_lt_of_ge enough) sz

theorem image_lt [Finite G] [Group.IsSolvable G] (f : G →* F) (sz : Nat.card f.range < 2^(i+1)) :
    Subgroup.derivedSeries G i ≤ f.ker := by
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  have h := image_bound f.rangeRestrict (length_lt _ sz)
  intro x hx
  exact congrArg Subtype.val (show f.rangeRestrict x = 1 from h hx)

end BGT.Gap.Power.Length
