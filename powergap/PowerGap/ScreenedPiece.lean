/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshMean
public import PowerGap.OrderVariance

/-! The only purity terms required are those projected on both sides in every selected slot. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def screenedPiece (q : Finset D) (M : Type) [Fintype M] [DecidableEq M] (s : Finset I)
    (a b : (I → D) × (I → D)) :=
  (walshMask q s a.1 * walshMask q s a.2 * (walshMask q s b.1 * walshMask q s b.2)) * piece M s a b

theorem screened_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) a * weight (taggedRows f u) b)
      - diag a.1 a.2 * diag b.1 b.2 =
        ∑ s ∈ univ.powerset.erase ∅, screenedPiece q M s a b := by
  simp only [weight,taggedRows,← prod_mul_distrib]
  rw [mean_prod (fun i (v : Table M D) =>
    gram (tagged f v) (a.1 i) (a.2 i) * gram (tagged f v) (b.1 i) (b.2 i))]
  simp only [tagged_cov M h]
  rw [prod_add, sum_erase_eq_sub (by simp)]
  simp only [screenedPiece,walshMask,piece,prod_mul_distrib,prod_empty,one_mul,mul_assoc,
    sdiff_empty,diag_prod]

def screened (q : Finset D) (s : Finset I) (v : (I → D) → E) (x : I → D) :=
  walshMask q s x • v x

theorem screened_quad (M : Type) [Fintype M] [DecidableEq M]
    (q : Finset D) (s : Finset I) (v : (I → D) → E) :
    quad (screenedPiece q M s) (pairs v) = quad (piece M s) (pairs (screened q s v)) := by
  simp only [quad,screenedPiece,pairs,screened,TensorProduct.inner_tmul,
    real_inner_smul_left,real_inner_smul_right]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem screened_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => ‖sampled (taggedRows f u) v - raw v‖^2) ≤
      ∑ s ∈ univ.powerset.erase ∅, (2 / (Fintype.card M:ℝ))^s.card *
        purity (splitSet s D) (screened q s v) := by
  simp only [sampled,raw_mix]
  rw [mix_variance (fun u : I → Table M D => weight (taggedRows f u)) _ _
    (mean_tagged_weight M h)]
  simp_rw [screened_cov M h]
  rw [quad_sum _ (screenedPiece q M)]
  exact sum_le_sum fun s _ => (screened_quad _ _ _ _).trans_le (second_piece M _ _)

end Sketch
end BGT.Gap.Power.Rotations
