/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMomentWords

/-! Changing the two bases of a packing estimate while retaining room for the next fine net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem round_grid (big : 120000000 ≤ t) (lg : t ≤ m)
    (pd : 0 < D) (sd : D ≤ 6000000) (low : m^D ≤ t^n) :
    ∃ y : ℕ, m ≤ y ∧ t^n ≤ y^D ∧ y^D ≤ t^(n+1) := by
  obtain ⟨y,r,a,b⟩ := Fractional.round pd (by omega : 2*D+1 ≤ m) low
  refine ⟨y,r,a,?_⟩
  rw [pow_succ']
  exact b.trans (Nat.mul_le_mul_right _ (by omega))

theorem grid_lower (pos : 0 < t) (pd : 0 < D) (l : y^D ≤ t^n)
    (v : n*w ≤ D*x) : y^w ≤ t^x := by
  apply (Nat.pow_le_pow_iff_left pd.ne').mp
  rw [← pow_mul,← pow_mul,mul_comm w,mul_comm x,pow_mul y]
  exact (Nat.pow_le_pow_left l w).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right pos v))

theorem cover_weaken (cp : CoveredProducts p d (2^G) H)
    (pp : 0 < p) (len : p ≤ q) (dim : n ≤ d) (cheap : G ≤ A)
    (budget : U ≤ H) : CoveredProducts q n (2^A) U := by
  intro E _ _ _ _ W B d' h sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) cheap)
  refine cp W B (d'.trans dim) (h.trans (Nat.pow_le_pow_right (by decide) budget)) sep ?_
  intro X hx
  obtain ⟨Y,l,e⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,l,e.trans (precision_shrink pp len)⟩

def GridCovers (t n A : ℕ) :=
  ∀ i : ℕ, CoveredProducts (2^(t^22670000)) n (2^(t^(A+4*i))) (t^(A+4*(i+1)+2))

end Front
end BGT.Gap.Power.Rotations
