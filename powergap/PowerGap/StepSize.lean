/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Matrices

/-! Valid numerical parameters for a change of scales. The ratio of
logarithmic radii is 10000. The exponent k in the volume cap may
grow by a factor as large as 10000^3 at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

set_option exponentiation.threshold 25000000

variable {m n k J L : ℕ}

theorem horizon (high : 100 ≤ n) : 140*(10000*n) ≤ 2^n := by
  induction n,high using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem power_room (high : 100 ≤ n) (e : J = 2^n) :
    64 ≤ J ∧ n+2 ≤ J ∧ 10000*n ≤ J ∧ (2^(10000*n):ℕ) = J^10000 := by
  refine ⟨?_,?_,?_,?_⟩
  · have q := horizon high
    omega
  · have q := horizon high
    omega
  · have q := horizon high
    omega
  rw [e,← pow_mul,mul_comm 10000]

theorem build_room (high : 100 ≤ n) (e : J = 2^n) (hm : m = 10000*n)
    (hl : L = 2^m) (kp : 0 < k) (le : k ≤ m^3) :
    Scale L m k (4*J^5022) := by
  obtain ⟨big,nn,jm,r⟩ := power_room high e
  rw [← hm,← hl] at r
  rw [← hm] at jm
  have p : 0 < J := by omega
  have g {a : ℕ} (ha : a ≤ 10000) : J^a ≤ L :=
    (Nat.pow_le_pow_right p ha).trans_eq r.symm
  have jl : J ≤ L := (pow_one J).symm.le.trans (g (by decide))
  have kj : k ≤ J^3 := le.trans (Nat.pow_le_pow_left jm _)
  have w : m*k ≤ J^4 :=
    (Nat.mul_le_mul jm kj).trans_eq (pow_succ' J 3).symm
  have k' := Nat.le_self_pow (by decide : 3 ≠ 0) J
  have w' := Nat.le_self_pow (by decide : 4 ≠ 0) J
  have c₃ := Nat.mul_le_mul_right (J^3) big
  have c₄ := Nat.mul_le_mul_right (J^4) big
  have cost : 8*(k+1)*m ≤ L := calc
    _ ≤ (J*J^3)*J := Nat.mul_le_mul (by omega) jm
    _ = J^5 := by ring
    _ ≤ L := g (by decide)
  have dim : 2*k+4 ≤ L := calc
    _ ≤ J*J^3 := by omega
    _ = J^4 := (pow_succ' _ _).symm
    _ ≤ L := g (by decide)
  have thin : 2*(m*k)+1 ≤ L := calc
    _ ≤ J*J^4 := by omega
    _ = J^5 := (pow_succ' _ _).symm
    _ ≤ L := g (by decide)
  refine ⟨hl,cost,kp,dim,thin,n,by omega,?_,?_,?_⟩
  · have exp : (8:ℕ)^(n+1) = 8 * J^3 := by
      rw [pow_succ',e,← pow_mul,mul_comm n, pow_mul]
      norm_num
    have m₁ := w.trans (Nat.pow_le_pow_right p (by decide : 4 ≤ 5022))
    rw [exp]
    calc
      _ ≤ (6*J^5022)*(8*J^3) := Nat.mul_le_mul_right _ (by omega)
      _ = 48*J^5025 := by ring
      _ ≤ J*J^5025 := Nat.mul_le_mul_right _ (by omega)
      _ = J^5026 := (pow_succ' _ _).symm
      _ ≤ L := g (by decide)
  · exact (Nat.mul_le_mul nn w).trans (((pow_succ' _ 4).symm.le).trans (g (by decide)))
  rw [hl,← pow_mul,mul_comm m 140,hm]
  exact Nat.pow_le_pow_right (by decide) (horizon high)

end BGT.Gap.Power
