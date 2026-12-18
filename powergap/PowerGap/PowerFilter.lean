/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlopeDegree

/-! A normalized determinant polynomial at a prescribed power. Its degree is at most h times d times (q minus one), also in moving eigenbases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def anglePeak (q : ℕ) (x y : ℝ) : ℝ := ((q:ℝ)^2)⁻¹ * turnSlope q x y

def peakRow (q : ℕ) (z : A → ℝ) (i : A) : ℝ := ∏ j, anglePeak q (z i) (z j)

def powerFilter (h q : ℕ) (z : A → ℝ) : ℝ :=
  ((Fintype.card A).choose h : ℝ)⁻¹ * elemSum (peakRow q z) h

theorem peak_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (q : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => anglePeak q (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(q-1)) := by
  have e (i : I) (j : A) :
      specOp (b i) (fun l => anglePeak q (z i j) (z i l)) =
      ((q:ℝ)^2)⁻¹ • specOp (b i) (fun l => turnSlope q (z i j) (z i l)) := by
    apply specOp_ext
    intro k
    rw [smul_apply,specOp_apply,smul_smul,anglePeak]
  simp_rw [e,smul_apply,real_inner_smul_left]
  exact Submodule.smul_mem _ _ (turnSlope_degree b unit z p q x y)

theorem filter_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (h q : ℕ) (lim : h ≤ Fintype.card A) :
    (fun i => powerFilter h q (z i)) ∈ W ^ ((q-1)*Fintype.card A*h) := by
  have e := double_det_degree c b (fun i j l => anglePeak q (z i j) (z i l)) (peak_degree b unit z p q)
  rw [pow_mul,pow_mul]
  exact Submodule.smul_mem _ _ (elem_degree c b (fun i => peakRow q (z i)) lim e)

omit [Fintype A] in
theorem peak_le {q : ℕ} (pos : 0 < q) {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |anglePeak q x y| ≤ 1 := by
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (turnSlope_le q a b) (by positivity)).trans
    (inv_mul_cancel₀ (by positivity)).le

omit [Fintype A] in
theorem peak_one {q : ℕ} (pos : 0 < q) : anglePeak q 1 1 = 1 := by
  rw [anglePeak,turnSlope_one,inv_mul_cancel₀ (by positivity)]

theorem filter_one {q h : ℕ} (pos : 0 < q) (lim : h ≤ Fintype.card A) :
    powerFilter h q (1 : A → ℝ) = 1 := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  simp only [powerFilter,elemSum,peakRow,Pi.one_apply,peak_one pos,prod_const_one,
    sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ d.ne']

end Sketch
end BGT.Gap.Power.Rotations
