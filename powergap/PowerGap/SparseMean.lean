/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallAverageRows
public import PowerGap.SummandTrace
public import PowerGap.CommutatorStep

/-! A scalar record bounds the exceptional entries in every row. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {a h : ℕ}
omit [DecidableEq (Rot E)]
theorem low_row_mean [Nontrivial E] (X : Rot E)
    (s : Finset (Rot E))
    (few : (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ∑ Y ∈ s, ⟪point X,point Y⟫ ≤ (s.card:ℝ)*(1/50) + h := by
  have z (Y : Rot E) (_ : Y ∈ s) :
      ⟪point X,point Y⟫ ≤ 1/50 + if 1/50 < ⟪point X,point Y⟫ then (1:ℝ) else 0 := by
    split
    · have b := real_inner_le_norm (point X) (point Y)
      rw [point_unit,point_unit] at b
      linarith
    · linarith
  refine (sum_le_sum z).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (Nat.cast_le.mpr few)

theorem mean_by_rows [Nontrivial E]
    (s : Finset (Rot E)) (many : 200*h ≤ s.card)
    (few : ∀ X ∈ s, (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ‖∑ X ∈ s, point X‖ ≤ (s.card:ℝ)/6 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  have g := sum_le_sum (s := s) fun X x => low_row_mean X s (few X x)
  rw [sum_const,nsmul_eq_mul] at g
  have h₁ : (200:ℝ)*h ≤ s.card := by exact_mod_cast many
  exact g.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg s.card)])

variable {P : Submodule ℝ E} {X₀ Y₀ : Rot P} {J : E →L[ℝ] E}

theorem high_lift [Nontrivial E] [Nontrivial P]
    (f : Shadows P.subtypeₗᵢ U X₀ σ) (g : Shadows P.subtypeₗᵢ V Y₀ σ)
    (nn : 0 ≤ σ) (sm : σ ≤ 1/1000) (dim : 500*dR Pᗮ ≤ dR P)
    (q : 1/50 < ⟪point X₀,point Y₀⟫) : 1/100 < bias J (U⁻¹*V) := by
  have r : Shadows P.subtypeₗᵢ (U⁻¹*V) (X₀⁻¹*Y₀) (σ+σ) := f.symm.mul g
  have v := (abs_le.mp (shadows_trace r (by positivity))).1
  have d : dR P + dR Pᗮ = dR E := by
    unfold dR
    exact_mod_cast P.finrank_add_finrank_orthogonal
  rw [point,point,frame_pair,tau_eq,lt_inv_mul_iff₀ dR_pos] at q
  apply lt_of_lt_of_le _ (real_le_bias _ _)
  rw [tau_eq,lt_inv_mul_iff₀ dR_pos]
  linarith only [q,d,dim,v,mul_le_mul_of_nonneg_left sm (dR_nonneg P),dR_nonneg P]

end Sketch
end BGT.Gap.Power.Rotations
