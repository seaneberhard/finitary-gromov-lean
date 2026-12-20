/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandOverlap
public import PowerGap.SummandPairs

/-! Many cosine eigenvalues have a small neighbourhood, uniformly inside every large set of indices. -/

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

namespace Spectrum
variable {I : Type} [Fintype I] {w : ℝ}

def around (z : I → ℝ) (w : ℝ) (i : I) : Finset I :=
  univ.filter (fun j => |z i-z j| ≤ w)

def Scattered (z : I → ℝ) (w : ℝ) (d m : ℕ) :=
  ∀ A : Finset I, d ≤ 4*A.card → ∃ i ∈ A, (around z w i).card ≤ m

theorem overlap_many (V : Rot E) (A : Finset (Axis E))
    (cost : 16*(k:ℝ)^2*w ≤ 1)
    (many : ∀ i ∈ A, m ≤ (around (angleValues V) w i).card) :
    A.card * (m * ((k:ℝ)/2)^2) ≤ 4 * ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation V i j := by
  rw [← overlap_total]
  refine le_trans ?_ (overlap_rows A (fun i => ∑ j, overlapCost V k i j)
    (fun i => sum_nonneg fun j _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  let T := around (angleValues V) w i
  refine le_trans ?_ (overlap_rows T (overlapCost V k (i,true)) (fun j => sq_nonneg _))
  have h : (m:ℝ) ≤ T.card := Nat.cast_le.mpr (many i hi)
  refine le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => overlap_large V k i j cost (mem_filter.mp hj).2

variable {Y₀ : Rot P} [Nontrivial E]

theorem shadows_scattered (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E < m*k) :
    Scattered (angleValues Y₀) w (finrank ℝ E) m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : dR E ≤ 4*A.card := by unfold dR; exact_mod_cast large
  have h : 384*dR E < (m:ℝ)*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (mul_pos (dR_pos (E := E)) (Nat.cast_pos.mpr r))
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
