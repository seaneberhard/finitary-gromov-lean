/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningMass

/-! Cauchy–Schwarz on all pairs of powers improves the trace bound on the exceptional rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 1200000

omit [FiniteDimensional ℝ E] in
theorem edge_squared (V : Rot E) (i j : ℕ) :
    edgeWeight V i j ^ 2 = adCorrelation V i j := by
  rw [edgeWeight, sq_abs, adCorrelation, map_mul, realTr_comm, ← map_mul]

omit [FiniteDimensional ℝ E] in
theorem edge_cauchy (V : Rot E) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, edgeWeight V i j)^2 ≤
    (n:ℝ)^2 * ∑ i ∈ range n, ∑ j ∈ range n, adCorrelation V i j := by
  have a := sum_mul_sq_le_sq_mul_sq ((range n) ×ˢ (range n))
    (fun _ => (1:ℝ)) (fun z => edgeWeight V z.1 z.2)
  simpa only [one_mul,one_pow,sum_product,edge_squared,sum_const,card_range,nsmul_eq_mul,
    card_product,Nat.cast_mul,Nat.cast_pow,mul_one,← sq] using a

variable [Nontrivial E]

theorem OpeningWord.edge_pairs (w : OpeningWord t v J W) (big : 600001 ≤ t) :
    ∑ i ∈ range (balancedLength t v), ∑ j ∈ range (balancedLength t v), edgeWeight W i j ≤
      (balancedLength t v:ℝ)^2*dR E / power t (v-103) := by
  let n : ℝ := balancedLength t v
  have tp : (3:ℝ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
  have p := power_pos big (v-103)
  have one : (1:ℝ) ≤ (t:ℝ)^205 := one_le_pow₀ (by linarith)
  have b : 1+2*(t:ℝ)^205 ≤ (t:ℝ)^206 := by
    rw [pow_succ' _ 205]
    linarith only [one,mul_le_mul_of_nonneg_right tp (by positivity : (0:ℝ) ≤ (t:ℝ)^205)]
  have k : (t:ℝ)^206 * (power t (v-103))^2 = n := by
    have lo := w.lo
    unfold n balancedLength power
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_add,show 206+(v-103)*2=2*v by omega]
  rw [le_div_iff₀ p]
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (dR_nonneg E))
  rw [mul_pow]
  have a := (Spectrum.ad_pairs w.squares le_rfl).trans
    (mul_le_mul_of_nonneg_left b (by positivity))
  refine (mul_le_mul_of_nonneg_right ((edge_cauchy _ _).trans
    (mul_le_mul_of_nonneg_left a (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  change n^2*(n*dR E^2*(t:ℝ)^206)*(power t (v-103))^2 = (n^2 * dR E)^2
  rw [mul_assoc,mul_assoc,k]
  ring

theorem OpeningWord.edge_gain (w : OpeningWord t v J W) (big : 600001 ≤ t)
    (P : Submodule ℝ E) :
    realTr (adjoint (edges P*adAverage W (balancedLength t v))*(edges P*adAverage W (balancedLength t v))) ≤
      4*dR P*dR E / power t (v-103) := by
  let L := balancedLength t v
  have pl : 0 < (L:ℝ) := Nat.cast_pos.mpr (balancedLength_pos big v)
  have sc : edges P * adAverage W L = (L:ℝ)⁻¹ • (edges P * adSum W L) := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_smul (edges P) (L:ℝ)⁻¹ (adSum W L y)
  change realTr (adjoint (edges P*adAverage W L)*(edges P*adAverage W L)) ≤ _
  rw [sc,realTr_scale_square]
  have a := (edge_sum P W L).trans
    (mul_le_mul_of_nonneg_left (w.edge_pairs big) (by have := dR_nonneg P; positivity))
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans ?_
  change ((L:ℝ)⁻¹)^2*(2*dR P*(L^2*dR E / power t (v-103))) ≤ _
  have pp := power_pos big (v-103)
  field_simp
  nlinarith only [mul_nonneg (dR_nonneg P) (dR_nonneg E)]

end Sketch
end BGT.Gap.Power.Rotations
