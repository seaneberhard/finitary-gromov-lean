/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestrictedLower

/-! Keep the orthogonal complement of the image of the good directions. Its dimension is at most the discarded rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F]
open Submodule ContinuousLinearMap
variable {H Q Z : Submodule ℝ F} {η ε : ℝ}

def captured (H Q : Submodule ℝ F) (N : F ⊗[ℝ] F) : Submodule ℝ F :=
  (H ⊓ Qᗮ).map (H.starProjection * mat N).toLinearMap

theorem captured_le (H Q : Submodule ℝ F) (N : F ⊗[ℝ] F) :
    captured H Q N ≤ H := by
  rintro _ ⟨w,_,rfl⟩
  exact H.starProjection_apply_mem (mat N w)

theorem remaining_rank (p : 0 < η) (good : ∀ z ∈ H ⊓ Qᗮ, η*‖z‖^2 ≤ ⟪N,dyad z⟫) :
    finrank ℝ (H ⊓ (captured H Q N)ᗮ : Submodule ℝ F) ≤ finrank ℝ Q := by
  let L := H ⊓ (captured H Q N)ᗮ
  have d : L ⊓ Qᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro v h
    have w : v ∈ H ⊓ Qᗮ := ⟨h.1.1,h.2⟩
    have u : ⟪H.starProjection (mat N v),v⟫ = 0 :=
      (mem_orthogonal _ _).mp h.1.2 _ ⟨v,w,rfl⟩
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr w.1,mat_inner] at u
    have a : η * ‖v‖^2 ≤ 0 := (good v w).trans_eq u
    have x := nonpos_of_mul_nonpos_right a p
    exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm x (sq_nonneg _))))
  have r := finrank_sup_add_finrank_inf_eq L Qᗮ
  rw [d,finrank_bot,add_zero] at r
  change finrank ℝ L ≤ _
  have v := Q.finrank_add_finrank_orthogonal
  have w := (L ⊔ Qᗮ).finrank_le
  omega

theorem remaining_norm (h : Z ≤ H) (z : F) :
    ‖(H ⊓ Zᗮ : Submodule ℝ F)ᗮ.starProjection z‖ ≤ ‖Hᗮ.starProjection z‖+‖Z.starProjection z‖ := by
  let L := H ⊓ Zᗮ
  let v := H.starProjection z-Z.starProjection z
  have m : v ∈ L := by
    refine ⟨H.sub_mem (H.starProjection_apply_mem _) (h (Z.starProjection_apply_mem _)),?_⟩
    refine (mem_orthogonal _ _).mpr fun u a => ?_
    rw [show v = _-_ from rfl,inner_sub_right,← inner_starProjection_left_eq_right,
      ← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (h a),
      starProjection_eq_self_iff.mpr a,sub_self]
  have q : Lᗮ.starProjection v = 0 := by
    rw [starProjection_orthogonal_val,starProjection_eq_self_iff.mpr m,sub_self]
  have b := Lᗮ.norm_starProjection_apply_le (z-v)
  rw [map_sub,q,sub_zero,show z-v = Hᗮ.starProjection z+Z.starProjection z by
    rw [starProjection_orthogonal_val]; unfold v; abel] at b
  exact b.trans (norm_add_le _ _)

end Sketch
end BGT.Gap.Power.Rotations
