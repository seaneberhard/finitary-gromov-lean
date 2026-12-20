/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandTrace
public import PowerGap.AdMoment

/-! A trace-square estimate for powers after restriction and orthogonal correction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {Y₀ : Rot P}

omit [FiniteDimensional ℝ E] in
theorem shadows_repeat (a : Shadows P.subtypeₗᵢ U Y₀ ε) (j : ℕ) :
    Shadows P.subtypeₗᵢ (U^j) (Y₀^j) (j*ε) := by
  induction j with
  | zero =>
    intro v
    rw [pow_zero,pow_zero]
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    simp
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact ih.mul a

theorem shadows_correlation (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε)
    {i j : ℕ} (h : i < k) (w : j < k)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) :
    adCorrelation Y₀ i j ≤ 2*adCorrelation U i j + 2*δ^2 := by
  have z : Shadows P.subtypeₗᵢ ((U^i)⁻¹*U^j) ((Y₀^i)⁻¹*Y₀^j) (j*ε+i*ε) :=
    (shadows_repeat a i).symm.mul (shadows_repeat a j)
  have e := shadows_trace z (by positivity)
  have c := dR_nonneg P
  have g := e.trans (le_trans (by gcongr) small)
  have u := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at u
  unfold adCorrelation
  nlinarith only [u,sq_nonneg (2*realTr (op ((U^i)⁻¹*U^j)) - realTr (op ((Y₀^i)⁻¹*Y₀^j)))]

theorem shadows_pairs [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2) :
    ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation Y₀ i j ≤ 6*(k:ℝ)*dR E^2 := by
  have b (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) :=
    shadows_correlation a nn (mem_range.mp hi) (mem_range.mp hj) small
  refine (sum_le_sum (fun i hi => sum_le_sum (b i hi))).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith only [light.pairs le_rfl,mul_le_mul_of_nonneg_left dim (Nat.cast_nonneg k)]

end Sketch
end BGT.Gap.Power.Rotations
