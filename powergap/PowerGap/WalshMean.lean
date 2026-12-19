/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshGram
public import PowerGap.MultiGram

/-! Covariance of the repeated lists vanishes whenever an exceptional coordinate is selected. -/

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

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

abbrev taggedRows (f : D → L → Bool) (u : I → Table M D) := fun i => tagged f (u i)

def gate (q : Finset D) (a : D) : ℝ := if a ∈ q then 1 else 0

def walshMask (q : Finset D) (s : Finset I) (x : I → D) := ∏ i ∈ s, gate q (x i)

theorem mean_tagged (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) x y) = diag x y := by
  simp only [tagged_gram h]
  by_cases r : x ∈ q ∧ y ∈ q <;> simp [r,mean_gram]

theorem mean_tagged_weight (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (p : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) p) = diag p.1 p.2 := by
  unfold weight taggedRows
  rw [mean_prod (fun i v => gram (tagged f v) (p.1 i) (p.2 i))]
  simp only [mean_tagged M h,diag_prod]

theorem tagged_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b c d : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) a b * gram (tagged f u) c d) =
      gate q a * gate q b * (gate q c * gate q d) * cov M a b c d + diag a b * diag c d := by
  have k (x y : D) (z : ¬(x ∈ q ∧ y ∈ q)) : gate q x * gate q y = 0 := by
    unfold gate; split_ifs <;> simp_all
  by_cases s : a ∈ q ∧ b ∈ q
  · by_cases t : c ∈ q ∧ d ∈ q
    · simp [gate,s.1,s.2,t.1,t.2,tagged_gram h,cov]
    have p (u : Table M D) : gram (tagged f u) c d = diag c d := by rw [tagged_gram h,ite_eq_right t]
    simp only [k _ _ t,p,← expect_mul,mean_tagged M h,mul_zero,zero_mul,zero_add]
  have p (u : Table M D) : gram (tagged f u) a b = diag a b := by rw [tagged_gram h,ite_eq_right s]
  simp only [k _ _ s,p,← mul_expect,mean_tagged M h,zero_mul,zero_add]

end Sketch
end BGT.Gap.Power.Rotations
