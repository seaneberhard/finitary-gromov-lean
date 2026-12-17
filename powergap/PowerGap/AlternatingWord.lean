/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrbitTest

/-! Inserting the commutator at each occurrence of the moving letter in an alternating product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J K H X Y Z B : E →L[ℝ] E} {k m : ℕ}

def altWord (X Y : E →L[ℝ] E) (k : ℕ) := Y*(X*Y)^k

def insertTerm (X Y H : E →L[ℝ] E) (i j : ℕ) :=
  (Y*X)^i*H*altWord X Y j - altWord X Y i*H*(X*Y)^j

def insertions (X Y H : E →L[ℝ] E) (k : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ range (k+1), insertTerm X Y H i (k-i)

theorem alt_zero (X Y : E →L[ℝ] E) : altWord X Y 0 = Y := by
  simp [altWord]

theorem alt_succ (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y (k+1) = Y*X*altWord X Y k := by
  rw [altWord,altWord,pow_succ']
  simp only [mul_assoc]

theorem alt_reverse (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y k = (Y*X)^k * Y := by
  induction k with
  | zero => simp [alt_zero]
  | succ k ih => rw [alt_succ,ih,pow_succ']; simp only [mul_assoc]

theorem alt_power (X Y : E →L[ℝ] E) (k : ℕ) :
    X * altWord X Y k = (X*Y)^(k+1) := by
  rw [altWord,← mul_assoc,← pow_succ']

theorem insert_zero (X Y H : E →L[ℝ] E) : insertions X Y H 0 = H*Y - Y*H := by
  simp [insertions,insertTerm,alt_zero]

theorem insertTerm_step (X Y H : E →L[ℝ] E) (i j : ℕ) :
    insertTerm X Y H (i+1) j = Y*X*insertTerm X Y H i j := by
  rw [insertTerm,insertTerm,pow_succ',alt_succ]
  simp only [mul_sub,mul_assoc]

theorem insert_succ (X Y H : E →L[ℝ] E) (k : ℕ) :
    insertions X Y H (k+1) =
      (H*Y-Y*H)*(X*altWord X Y k)+Y*(X*insertions X Y H k) := by
  rw [insertions,sum_range_succ',add_comm,insertions,← mul_assoc Y X,Finset.mul_sum]
  congr 1
  · rw [Nat.sub_zero,insertTerm,pow_zero,one_mul,alt_zero,alt_succ,alt_power,sub_mul,
      ← alt_power]
    simp only [mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub,insertTerm_step]

theorem alt_small (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    ‖altWord X Y k‖ ≤ 1 := by
  induction k with
  | zero => rwa [alt_zero]
  | succ k ih => rw [alt_succ]; exact mul_small (mul_small y x) ih

theorem pow_small (x : ‖X‖ ≤ 1) (k : ℕ) : ‖X^k‖ ≤ 1 := by
  induction k with
  | zero => simpa only [pow_zero,map_one] using norm_op (1 : Rot E)
  | succ k ih => rw [pow_succ]; exact mul_small ih x

def Thin (H : E →L[ℝ] E) (ε : ℝ) :=
  ∀ D : E →L[ℝ] E, ‖D‖ ≤ 1 → |tau (D*H)| ≤ ε

variable {ε : ℝ}

theorem Thin.sandwich (h : Thin H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    |tau (X*H*Y)| ≤ ε := by
  rw [tau_comm,← mul_assoc]
  exact h _ (mul_small y x)

theorem Thin.term (h : Thin H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (i j : ℕ) :
    |tau (B*insertTerm X Y H i j)| ≤ 2*ε := by
  rw [insertTerm,mul_sub,map_sub,two_mul]
  simp only [← mul_assoc]
  exact (abs_sub _ _).trans (add_le_add
    (h.sandwich (mul_small b (pow_small (mul_small y x) _)) (alt_small x y j))
    (h.sandwich (mul_small b (alt_small x y i)) (pow_small (mul_small x y) _)))

theorem Thin.insert (h : Thin H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (k : ℕ) :
    |tau (B*insertions X Y H k)| ≤ (k+1:ℝ)*(2*ε) := by
  rw [insertions,mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.term x y b i (k-i)).trans_eq
    (by simp))

end Sketch
end BGT.Gap.Power.Rotations
