/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshTags
public import PowerGap.WalshSigns

/-! The repeated list has a deterministic block and the original random Gram matrix on the remaining coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool}

def tagged (f : D → L → Bool) (u : Table M D) : Table (M × (L → Bool)) D :=
  fun j => decide (0 < signAt u (j.1.1,j.2) * walsh (f j.2) j.1.2)

omit [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq L] in
theorem tagged_sign (f : D → L → Bool) (u : Table M D) (m : M) (w : L → Bool) (a : D) :
    signAt (tagged f u) ((m,w),a) = signAt u (m,a) * walsh (f a) w :=
  walsh_bit (f a) w (u (m,a))

omit [Fintype D] [DecidableEq D] in
theorem tagged_entry (f : D → L → Bool) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = gram u a b * diag (f a) (f b) := by
  rw [← walsh_mean,Fintype.expect_eq_sum_div_card]
  unfold gram
  rw [Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul_sum,Fintype.sum_prod_type]
  simp only [tagged_sign,mul_mul_mul_comm (signAt u (_,a)) (walsh _ _)]

omit [Fintype D] in
theorem tagged_gram [Nonempty M] (h : GoodTag q f) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = if a ∈ q ∧ b ∈ q then gram u a b else diag a b := by
  rw [tagged_entry]
  by_cases e : a=b
  · subst b; simp
  by_cases z : a ∈ q ∧ b ∈ q <;> simp [diag,h a b,z,e]

end Sketch
end BGT.Gap.Power.Rotations
