/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MediumOrbitExclusion
public import PowerGap.TightRound
public import PowerGap.LocalHypothesis

/-! An independent shorter packing theorem covers all small starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

def MediumScale (u : ℕ) :=
  ∀ v ≥ u, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^300001 →
    CoveredProducts (2^(v^154800)) m (2^(m*x^225899)) (x^525904)

theorem medium_scale (base : divisorBase ≤ u) : MediumScale u := by
  have c : Medium.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Medium.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have q : Medium.Sketch.divisorBase ≤ divisorBase := by
    rw [Medium.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) c) _
  intro v h x hx m mp md
  exact Medium.Sketch.projected_packing (q.trans (base.trans h)) hx mp md

theorem pilot_compare (up : 0 < u) (top : v^300001 ≤ u^(r+1))
    (line : (r+1)*x ≤ 300001*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (300001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

variable {t : ℕ}
theorem pilot_fine (up : 0 < u) (xf : u^r ≤ v^300001)
    (line : x*300001 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (300001:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

theorem initial_cover (pilot : MediumScale t) (big : 6000001 ≤ t)
    (lower : t ≤ u) (m : ℕ) (dim : m ≤ t^3000000) (mp : 0 < m) (low : m ≤ u^2594000) :
    CoveredProducts (2^(t^1549998)) m (2^(u^4550000)) (u^4550004) := by
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have fit : u^300001 ≤ u^2595600 := Nat.pow_le_pow_right up (by decide)
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (T := u) (D := 300001) (n := u^2595600) (by decide) ((by decide : 2*300001+1 ≤ 6000001).trans (big.trans lower)) fit
  have top : x^300001 ≤ u^(2595600+1) := by
    rw [pow_succ' u 2595600]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  let v := min (t^10) x
  have vq : t ≤ v := le_min (Nat.le_self_pow (by decide) t) (lower.trans xq)
  have vx : v ≤ x := min_le_right _ _
  have md : m ≤ v^300001 := by
    rcases le_total (t^10) x with h|h
    · rw [show v=t^10 from min_eq_left h,← pow_mul]
      exact dim.trans (Nat.pow_le_pow_right tp (by decide))
    rw [show v=x from min_eq_right h]
    exact low.trans ((Nat.pow_le_pow_right up (by decide)).trans xf)
  have height : 2^(v^154800) ≤ 2^(t^1549998) := by
    apply Nat.pow_le_pow_right (by decide)
    refine (Nat.pow_le_pow_left (min_le_left (t^10) x) 154800).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by decide)
  have cost : m*x^225899 ≤ u^4550000 := by
    refine (Nat.mul_le_mul low (pilot_compare (r := 2595600) (x := 225899) (y := 1956000) up top (by decide : (2595600+1)*225899 ≤
      300001*1956000))).trans ?_
    rw [← pow_add]
  have fine : u^4550004 ≤ x^525904 :=
    pilot_fine (r := 2595600) (x := 4550004) (y := 525904) up xf (by decide)
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine pilot v vq x vx m mp md W B sz (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(v^154800):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations
