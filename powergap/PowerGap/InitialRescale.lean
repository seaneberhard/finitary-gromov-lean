/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedScale
public import PowerGap.TightRound

/-! An independent shorter packing theorem covers all small starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 40000000

variable {a t u m : ℕ}

private theorem change_base {x y r p i j : ℕ} (xp : 0 < x) (rp : r ≠ 0)
    (high : y^r ≤ x^p) (line : p*i ≤ r*j) : y^i ≤ x^j := by
  apply (Nat.pow_le_pow_iff_left rp).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul y]
  exact (Nat.pow_le_pow_left high i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right xp line))

theorem initial_rescale (start : 2*5030004+1 ≤ a) (base : a^7 ≤ t)
    (big : 6000001 ≤ t) (lower : t ≤ u) (dim : m ≤ t^3000000)
    (low : m ≤ u^2690000)
    (pack : ∀ v ≥ a, ∀ x ≥ v,
      CoveredProducts (2^(v^1016500)) (v^2999941) (2^(x^5029964)) (x^5030004)) :
    CoveredProducts (2^(t^1512398)) m (2^(u^4512400)) (u^4512404) := by
  have ap : 0 < a := by omega
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have at₀ : a ≤ t := (Nat.le_self_pow (by decide) a).trans base
  have fit : a^5030004 ≤ u^4512404 := by
    refine le_trans ?_ (Nat.pow_le_pow_left (base.trans lower) 4512404)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (by decide) start fit
  have upper : x^5030004 ≤ u^4512405 := by
    rw [show 4512405=4512404+1 by decide,pow_succ' u 4512404]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  have size : t^2999941 ≤ t^3000000 := Nat.pow_le_pow_right tp (by decide)
  obtain ⟨w,wq,wf,wc⟩ := Fractional.round (by decide)
    ((by decide : 2*2999941+1 ≤ 6000001).trans big) size
  have top : w^2999941 ≤ t^3000001 := by
    rw [show 3000001=3000000+1 by decide,pow_succ' t 3000000]
    exact wc.trans (Nat.mul_le_mul_right _ (by omega))
  let v := min w x
  have vq : a ≤ v := le_min (at₀.trans wq) xq
  have vx : v ≤ x := min_le_right _ _
  have md : m ≤ v^2999941 := by
    rcases le_total w x with h|h
    · rw [show v=w from min_eq_left h]
      exact dim.trans wf
    rw [show v=x from min_eq_right h]
    exact low.trans (change_base (show 0 < x by omega) (by decide) xf (by decide))
  have height : 2^(v^1016500) ≤ 2^(t^1512398) := by
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.pow_le_pow_left (min_le_left w x) 1016500).trans
      (change_base tp (by decide) top (by decide))
  have cost : x^5029964 ≤ u^4512400 := change_base up (by decide) upper (by decide)
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine pack v vq x vx W B (sz.trans md) (card.trans (Nat.pow_le_pow_right (by decide) xf)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(v^1016500):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations
