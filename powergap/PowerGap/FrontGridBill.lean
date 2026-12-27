/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridApply

/-! The cost at the actual dimension, with no assumption that the dimension is a power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


structure BandBill (t d k b : ℕ) : Prop where
  available : ∃ n A : ℕ, 0 < n ∧ d*t^10000 ≤ t^k*n ∧
    GridCovers t n A ∧ 53000000 ≤ A ∧ d*t^4 ≤ t^A ∧ t^(A+3) ≤ d*t^b

theorem band_bill (big : 120000000 ≤ t) (low : t^53999000 < d) (dim : d ≤ t^58260000)
    (enough : 4 ≤ r) (space : k ≤ 53999000)
    (give : ∀ e, 53999000 < e → e ≤ 58260000 →
      GridCovers t (t^(e+10000-k)) (e+r)) :
    BandBill t d k (r+4) := by
  have tp : 0 < t := by omega
  have ex : ∃ e : ℕ, d ≤ t^e := ⟨_,dim⟩
  let e := Nat.find ex
  have hi : e ≤ 58260000 := Nat.find_min' ex dim
  have u : d ≤ t^e := Nat.find_spec ex
  have l : 53999000 < e := by
    by_contra! j
    exact low.not_ge (u.trans (Nat.pow_le_pow_right tp j))
  have p : t^(e-1) < d := lt_of_not_ge (Nat.find_min ex (by omega : e-1 < e))
  refine ⟨t^(e+10000-k),e+r,by positivity,?_,give e l hi,by omega,?_,?_⟩
  · rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ e+10000),pow_add]
    exact Nat.mul_le_mul_right _ u
  · rw [pow_add]
    exact Nat.mul_le_mul u (Nat.pow_le_pow_right tp enough)
  · rw [show e+r+3=e-1+(r+4) by omega,pow_add]
    exact Nat.mul_le_mul_right _ p.le

end Front
end BGT.Gap.Power.Rotations
