/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MatTensor

/-! Basis-independent Hilbert–Schmidt identities and the quantitative matrix-space test for the scalar block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι]

theorem mat_frame (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    mat (∑ i, D (b i) ⊗ₜ[ℝ] (b i)) = D := by
  ext v
  rw [map_sum,_root_.sum_apply]
  simp only [mat_pure,rankOne_apply]
  conv => rhs; rw [← b.sum_repr' v]
  rw [map_sum]
  simp only [map_smul]

theorem rebuild (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ∑ i, mat T (b i) ⊗ₜ[ℝ] (b i) = T :=
  mat_injective (mat_frame _ _)

def vec (D : F →L[ℝ] E) :=
  let b := stdOrthonormalBasis ℝ F
  ∑ i, D (b i) ⊗ₜ[ℝ] (b i)

theorem mat_vec (D : F →L[ℝ] E) : mat (vec D) = D :=
  mat_frame _ _

theorem vec_mat (T : E ⊗[ℝ] F) : vec (mat T) = T :=
  rebuild _ _

theorem pair_inner (b : OrthonormalBasis ι ℝ F) (T S : E ⊗[ℝ] F) :
    ⟪T,S⟫ = ∑ i, ⟪mat T (b i),mat S (b i)⟫ := by
  conv => lhs; rw [← rebuild b S]
  simp only [inner_sum,mat_inner]

theorem pair_norm (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ‖T‖^2 = ∑ i, ‖mat T (b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,pair_inner b]
  simp only [real_inner_self_eq_norm_sq]

theorem vec_norm (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    ‖vec D‖^2 = ∑ i, ‖D (b i)‖^2 := by rw [pair_norm b,mat_vec]

theorem vec_bound (D : F →L[ℝ] E) : ‖vec D‖^2 ≤ finrank ℝ F * ‖D‖^2 := by
  let b := stdOrthonormalBasis ℝ F
  rw [vec_norm b]
  have h (i) (_ : i ∈ univ) : ‖D (b i)‖^2 ≤ ‖D‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((D.le_opNorm _).trans_eq (by
      rw [b.orthonormal.norm_eq_one,mul_one])) 2
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] [DecidableEq (Rot E)] {t i h : ℕ} {big : 6000001 ≤ t}
  {s : Finset I} {B : I → Rot E} {J K : E →L[ℝ] E} {P : Submodule ℝ (E ⊗[ℝ] E)}

theorem Ready.pair_space (a : Ready big i h s B J K)
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (congrIsometry U U) ≤
      blockTrack t i h*tower t 1165010)
    (dim : finrank ℝ P ≤ t^890000)
    (v : E ⊗[ℝ] E) (mem : v ∈ P) (norm : ‖v‖ ≤ 1) :
    Fits (mat v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.matrix_space (fun U => congrIsometry U U) mat mat_bound mat_act fixed dim ⟨v,mem⟩ norm

end BGT.Gap.Power.Rotations
