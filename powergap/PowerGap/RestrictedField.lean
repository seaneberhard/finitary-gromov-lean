/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplePrice

/-! Restrict the transverse field to any output subspace. The mixed norm and scalar upper estimate persist, while the mean energy decreases with the rank. -/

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

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

open ContinuousLinearMap
variable {H : Submodule ℝ F}

omit [DecidableEq (Rot F)] in
theorem mixed_projection (c : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) (H : Submodule ℝ F) :
    ‖mat (mixed (projected H f))‖ ≤ ‖mat (mixed f)‖ := by
  have d := projected_cont H c
  have y := projected_le H w
  obtain ⟨v,a,u⟩ := exists_diagonal (mixed_symmetric d y)
  refine diagonal_bound v v _ a u.eval (norm_nonneg _) (fun i => ?_)
  have eq : ⟪mat (mixed (projected H f)) (v i),v i⟫ = a i := by
    rw [u.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
      v.orthonormal.norm_eq_one,one_pow,mul_one]
  rw [← eq]
  refine ⟨mixed_pos d y _,?_⟩
  let W := vec (H.starProjection * mat (v i))
  have r : ‖W‖ ≤ 1 := (vec_left_contraction H.starProjection_norm_le _).trans_eq
    (by rw [vec_mat,v.orthonormal.norm_eq_one])
  have z : probeSq (projected H f) (mat (v i)) = probeSq f (mat W) := by
    dsimp [W]
    rw [mat_vec]
    simp only [probeSq,projected,inner_starProjection_left_eq_right]
    rfl
  rw [mixed_test d y,z,← mixed_test c w]
  have l := (le_opNorm (mat (mixed f)) W).trans
    (mul_le_of_le_one_right (norm_nonneg _) r)
  exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) r).trans l)

variable [Nontrivial F]

theorem Selected.projected_axis (s : Selected big k u B ν x M T) (H : Submodule ℝ F) (z : F) :
    ⟪moment (projected H (kept ν t x M T)),dyad z⟫ ≤ 4/dR F*‖z‖^2 := by
  rw [moment_project H s.smooth.cont s.smooth.bound]
  exact (s.axis _).1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (H.norm_starProjection_apply_le _) 2)
    (div_nonneg (by norm_num) dR_pos.le))

theorem Selected.projected_energy (s : Selected big k u B ν x M T) (H : Submodule ℝ F) :
    meanSq (projected H (kept ν t x M T)) ≤ (finrank ℝ H:ℝ)*(4/dR F) := by
  let e := stdOrthonormalBasis ℝ H
  rw [← projected_trace H s.smooth.cont s.smooth.bound]
  have p (i) (_ : i ∈ univ) :
      ⟪moment (projected H (kept ν t x M T)),dyad (e i : F)⟫ ≤ 4/dR F :=
    (s.projected_axis H _).trans_eq (by rw [norm_coe,e.orthonormal.norm_eq_one,one_pow,mul_one])
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum p

end Sketch
end BGT.Gap.Power.Rotations
