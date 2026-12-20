/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TrackedCorner

/-! An entropy bound quadratic in the codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {δ ρ σ ε : ℝ} {i j : I}


variable [FiniteDimensional ℝ F] [Finite I]

theorem corner_cost (P Q : Submodule ℝ F) (s : Finset I) (A : I → Rot F) (l : ℕ) :
    cost s (fun i => cornerMap P Q (A i)) ((2:ℝ)^l)⁻¹ ≤
      2^((l+3)*(finrank ℝ P * finrank ℝ Q)) := by
  have a := unit_family_cost s (fun i => cornerMap P Q (A i)) (fun _ _ => corner_bound _ _ _) l
  rwa [← (LinearMap.toContinuousLinearMap : (P →ₗ[ℝ] Q) ≃ₗ[ℝ] P →L[ℝ] Q).finrank_eq,
    Module.finrank_linearMap] at a

theorem Tracks.square_price {l k : ℕ} (a : Tracks s A B L R δ)
    (ne : s.Nonempty) (sp : 0 ≤ σ) (dp : 0 ≤ δ)
    (fit : σ+4*δ+((2:ℝ)^l)⁻¹ ≤ ρ) (dim : finrank ℝ F ≤ finrank ℝ E + k) :
    price s A ρ ≤ 2^((l+3)*(k*k))*price s B σ := by
  have size (V : E →ₗᵢ[ℝ] F) : finrank ℝ V.toLinearMap.rangeᗮ ≤ k := by
    have rank := LinearMap.finrank_range_of_inj (f := V.toLinearMap) V.injective
    have d := V.toLinearMap.range.finrank_add_finrank_orthogonal
    omega
  obtain ⟨u,sub,_,keep,c⟩ := select_data ne (by positivity)
    (corner_cost L.toLinearMap.rangeᗮ R.toLinearMap.rangeᗮ s A l) (fun i => op (A i)) ρ
  refine keep.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (size L) (size R)))) ?_)
  obtain ⟨g,m,b⟩ := realization s (fun i => op (B i)) σ
  exact cells.bound ⟨g,(card_le_card (image_subset_image sub)).trans m,
    fun i hi j hj diff eq => a.with_columns (sub hi) (sub hj) sp dp (by positivity)
      (by linarith only [fit]) (b _ (sub hi) _ (sub hj) diff eq)
      (a.corner_column (sub hi) (sub hj) dp (by positivity) (c _ hi _ hj))⟩

end BGT.Gap.Power.Rotations
