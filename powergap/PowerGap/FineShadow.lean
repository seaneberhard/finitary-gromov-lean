/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking
public import PowerGap.TightRound

/-! A fine count proportional to the original dimension rather than
the dimension allowed at the variable scale. A uniform packing result
with equal leading exponents for the two counts now suffices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch
open Finset

variable {v u m i x D G R p : ℕ}

/-- This is the amount needed to pay for all marked coordinates in one step. -/
def fineBits (m v R x : ℕ) := m*x^R*(2*v^3)

theorem shadow_fine (le : v^(R+i) ≤ x^R) :
    m*(2*v^(R+(i+1)))*v^2 ≤ fineBits m v R x := by
  unfold fineBits
  rw [← add_assoc R i,pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m le))
  exact le_of_eq (by ring)

theorem fineBits_old (big : 2 ≤ v) (vx : v ≤ x) (dim : m ≤ v^D) :
    fineBits m v R x ≤ x^(D+R+4) := by
  unfold fineBits
  rw [pow_add x (D+R) 4,pow_add x D R,show x^4 = x*x^3 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (dim.trans (Nat.pow_le_pow_left vx _)))
    (Nat.mul_le_mul (big.trans vx) (Nat.pow_le_pow_left vx _))

theorem fineBits_round (big : 6 ≤ v) (start : 2*(D+G)+1 ≤ v)
    (pos : 0 < D+G) (vx : v ≤ x) (wide : v^D ≤ 2*m) :
    ∃ y ≥ v, y^(D+G) ≤ m*x^(G+1) ∧ fineBits m v (G+1) x ≤ y^(D+G+4) := by
  let n := m*x^(G+1)
  have hi : v^(D+G) ≤ n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [pow_add]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul wide (Nat.pow_le_pow_left vx G))).trans ?_
    unfold n
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : 4 ≤ x)))
    exact le_of_eq (by ring)
  obtain ⟨y,b,l,h⟩ := Fractional.round pos start hi
  have ypos : 0 < y := by omega
  have val : 1 ≤ y^(D+G) := one_le_pow₀ ypos
  have nn : n ≤ 3*y^(D+G) := by omega
  refine ⟨y,b,by change y^(D+G) ≤ n; omega,?_⟩
  unfold fineBits
  refine (Nat.mul_le_mul nn (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 3))).trans ?_
  rw [pow_add y (D+G) 4]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show 6*y^3 ≤ y^4 from
    (Nat.mul_le_mul_right _ (by omega : 6 ≤ y)).trans_eq (pow_succ' y 3).symm))
  exact le_of_eq (by ring)

/-- There is no growth in the dimension multiplier as the fine scale increases. -/
theorem fineBits_cover (big : 6 ≤ v) (start : 2*(D+G)+1 ≤ v)
    (pos : 0 < D+G) (wide : v^D ≤ 2*m)
    (range : ∀ y ≥ v, CoveredProducts p (v^D) (2^(y^(D+G))) (y^(D+G+4)))
    (dim : m ≤ v^D) :
    ∀ x ≥ v, CoveredProducts p m (2^(m*x^(G+1))) (fineBits m v (G+1) x) := by
  intro x vx
  obtain ⟨y,vy,price,room⟩ := fineBits_round big start pos vx wide
  intro E _ _ _ _ W B d f sep cover
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) price)
  exact range y vy W B (d.trans dim)
    (f.trans (Nat.pow_le_pow_right (by decide) room)) sep cover

end BGT.Gap.Power.Rotations.Sketch
