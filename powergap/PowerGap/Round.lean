/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockTarget

/-! Integer rescaling of the strict exponent test. The dimension and both logarithmic sizes can all be fixed powers of one natural number. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {n n' p p' h h' m t : ℕ}

theorem packing_mono (small : RotationPacking p' n' h') (hp : 0 < p') (room : p' ≤ p)
    (dim : n ≤ n') (target : h' ≤ h) : RotationPacking p n h := by
  intro E _ _ _ _ W B d cost sep far cover
  refine (small W B (d.trans dim) (cost.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left dim _))) sep far ?_).trans_le target
  intro U hu
  have unit : 1 ∈ symmetric W := mem_insert_self _ _
  obtain ⟨X,hx,dist⟩ := cover U (pow_subset_pow_right unit room hu)
  refine ⟨X,hx,dist.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr room) _)

/-- Round the outer dimension up to a D-th power at the price of at
most one power of the new variable in the lower estimate. -/
theorem round_up {D N : ℕ} (dp : 0 < D) (big : 2*D+1 ≤ N) (high : N^D ≤ n) :
    ∃ t : ℕ, N ≤ t ∧ n ≤ t^D ∧ t^(D-1) ≤ n := by
  have ex : ∃ a : ℕ, n ≤ a^D := ⟨n,Nat.le_self_pow dp.ne' n⟩
  let t := Nat.find ex
  have first : n ≤ t^D := Nat.find_spec ex
  have nt : N ≤ t := by
    by_contra! e
    exact (Nat.pow_lt_pow_left e dp.ne').not_ge (high.trans first)
  refine ⟨t,nt,first,?_⟩
  have tp : 0 < t := by omega
  have prior : (t-1)^D < n := lt_of_not_ge fun le =>
    (by have h : t ≤ t-1 := Nat.find_min' ex le
        omega)
  have eq : t-1+1 = t := by omega
  have b := binomial_block (q := t-1) (d := D) (by omega) (by omega)
  rw [eq] at b
  apply Nat.le_of_mul_le_mul_right _ tp
  rw [← pow_succ,Nat.sub_add_cancel dp]
  exact b.trans ((Nat.mul_le_mul (by omega : 2 ≤ t) prior.le).trans_eq (mul_comm _ _))

theorem price_power {a b j k : ℕ} (tp : 0 < t) (jp : 0 < j) (room : a*j ≤ b*k)
    (size : t^b ≤ n) (h : n^k ≤ m^j) : t^a ≤ m := by
  by_contra! neg
  refine (Nat.pow_lt_pow_left neg jp.ne').not_ge ?_
  rw [← pow_mul]
  have e := Nat.pow_le_pow_left size k
  rw [← pow_mul] at e
  exact (Nat.pow_le_pow_right tp room).trans (e.trans h)

def OneParameter : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    RotationPacking (2^(t^1578000)) (t^3000000) (2^(t^4578000))

theorem OneParameter.saving (H : OneParameter) : RotationSaving := by
  obtain ⟨T,pack⟩ := H
  let N := T+6000001
  refine ⟨N^3000000,fun n m h hi hor size => ?_⟩
  obtain ⟨t,nt,up,lo⟩ := round_up (D := 3000000) (N := N) (by decide)
    (by unfold N; omega) hi
  have tp : 0 < t := by unfold N at nt; omega
  have tt : T ≤ t := by unfold N at nt; omega
  intro E _ _ _ _ A B d c sep far cov
  refine packing_mono (pack t tt) (by positivity)
    (Nat.pow_le_pow_right (by decide) ?_) up (Nat.pow_le_pow_right (by decide) ?_) A B d c sep far cov
  · exact price_power tp (by decide) (by decide) lo hor
  exact price_power tp (by decide) (by decide) lo size

end BGT.Gap.Power.Rotations
