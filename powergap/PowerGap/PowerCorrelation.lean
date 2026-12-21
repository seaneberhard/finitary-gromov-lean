/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandScattered
public import PowerGap.BalancedAdjoint

/-! A common estimate for the initial and subsequent powers, allowing a loss in the sum of correlations. -/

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

variable {p : ℕ}

/-- A normalized upper bound for correlations of the first k powers.
The parameter p pays for trace loss during the preliminary step. -/
structure PairAllowance (k : ℕ) (U : Rot E) (p : ℕ) : Prop where
  pos : 1 ≤ p
  pairs : ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation U i j ≤ 2*(k:ℝ)*dR E^2*p

variable [Nontrivial E]

theorem Disc.Light.allowance (h : Disc.Light k U) : PairAllowance k U 1 := by
  exact ⟨le_rfl,by simpa using h.pairs le_rfl⟩

theorem balanced_allowance {t : ℕ} (big : 3 ≤ t)
    (h : ∑ j ∈ range k, tau (op (U^(j+1)))^2 ≤ (t:ℝ)^315) :
    PairAllowance k U (t^316) := by
  have tp : (3:ℝ) ≤ t := by exact_mod_cast big
  have o : (1:ℝ) ≤ (t:ℝ)^315 := one_le_pow₀ (by linarith)
  have z : 1+2*(t:ℝ)^315 ≤ 2*((t^316:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_succ' _ 315]
    linarith only [o,mul_le_mul_of_nonneg_right tp (by positivity : (0:ℝ) ≤ (t:ℝ)^315)]
  refine ⟨one_le_pow₀ (by omega), (Spectrum.ad_pairs h le_rfl).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (k:ℝ)*dR E^2)]

omit [Nontrivial E] in
theorem shadows_pairs_weighted (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : PairAllowance k U p)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2) :
    ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation Y₀ i j ≤ 6*(k:ℝ)*dR E^2*p := by
  have b (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) :=
    shadows_correlation a nn (mem_range.mp hi) (mem_range.mp hj) small
  refine (sum_le_sum (fun i hi => sum_le_sum (b i hi))).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast light.pos
  linarith only [light.pairs,mul_le_mul_of_nonneg_left dim (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)*dR E^2)]

namespace Spectrum
variable {w : ℝ}
theorem shadows_weighted (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : PairAllowance k U p)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E*p < m*k) :
    Scattered (angleValues Y₀) w (finrank ℝ E) m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs_weighted sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : dR E ≤ 4*A.card := by unfold dR; exact_mod_cast large
  have h : 384*dR E*p < (m:ℝ)*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (mul_pos (dR_pos (E := E)) (Nat.cast_pos.mpr r))
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
