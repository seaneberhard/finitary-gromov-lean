/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintSum
public import PowerGap.SparseProduct
public import PowerGap.SparseBalance

/-! A fifth-power bound for supports through size four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

set_option maxHeartbeats 800000 in
theorem sparse_sum {b : ℝ} (p : PosFamily A θ) (bp : 0 ≤ b) (pd : 0 ≤ δ) (cp : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^5*δ ≤ c^5)
    (sz : ∀ i, (S i).card = h) (size : h ≤ 4)
    (variance : ∀ x, ‖x‖ = 1 → (∑ i, A i) x = ‖∑ i, A i‖ • x →
      ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ b*‖∑ i, A i‖)
    (distinct : ∀ i j k l m,
      Disjoint (S i) (S j) → Disjoint (S i) (S k) → Disjoint (S j) (S k) →
      Disjoint (S i) (S l) → Disjoint (S j) (S l) → Disjoint (S k) (S l) →
      Disjoint (S i) (S m) → Disjoint (S j) (S m) → Disjoint (S k) (S m) →
      Disjoint (S l) (S m) → ‖A i * (A j * (A k * (A l * A m)))‖ ≤ δ) :
    ‖∑ i, A i‖ ≤ 10^34*b+10000*c := by
  by_contra! hi
  obtain ⟨x,n,e⟩ := p.attain hi (by positivity)
  let u := ‖∑ i, A i‖
  change 10^34*b+10000*c < u at hi
  have up : 0 ≤ u := norm_nonneg _
  obtain ⟨f,g⟩ := sparse_good A up sz e (variance x n e)
    (by linarith only [hi,cp])
  have lo : u ≤ 625*(paintMean h*u) := by
    have low : (1/5:ℝ)^4 ≤ paintMean h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    linarith only [mul_le_mul_of_nonneg_right low up]
  have bc : paintMean h*u ≤ u := mul_le_of_le_one_left up
    (pow_le_one₀ (by norm_num) (by norm_num))
  have z (a : Fin 5) := p.portion (colorCell S a f)
  have y := sparse_product up n lo bc (z 0) (z 1) (z 2) (z 3) (z 4)
    (g 0) (g 1) (g 2) (g 3) (g 4)
  have l := (paint_product_le f pd distinct).trans fit
  have v : 10000*c < u := by linarith only [hi,bp]
  linarith only [y,l,pow_lt_pow_left₀ v (by positivity) (by decide : (5:ℕ) ≠ 0),pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations
