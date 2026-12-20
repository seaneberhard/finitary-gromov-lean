/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PenaltyShape

/-! Control the squared transverse component in a fixed direction by a conditional second moment and a Gaussian coordinate. -/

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

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [Nonempty I]

variable [Nontrivial F]

omit [Nontrivial F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem bary_sq (ν : Law F) (x z : F) : ⟪bary ν x,z⟫^2 ≤ ⟪second ν x,dyad z⟫ := by
  rw [second_test]
  let a := ⟪bary ν x,z⟫
  have u := mean_mono ν (W := fun V => 2*a*⟪V x,z⟫-a^2) (Z := fun V => ⟪V x,z⟫^2)
    (fun V => by linarith only [sq_nonneg (⟪V x,z⟫-a)])
  rw [mean_sub,ν.factor,ν.mean_const,← ν.mean_inner] at u
  unfold a bary at *
  linarith only [u]

omit [MeasurableSpace F] [BorelSpace F] in
theorem radial_sq (g z : F) : ⟪radial (√(dR F)) g,z⟫^2 ≤ ⟪z,g⟫^2 / dR F := by
  have p : 0 < dR F := dR_pos
  have s := radial_pos (Real.sqrt_pos.mpr p) g
  rw [radial,real_inner_smul_left,real_inner_comm z g,mul_pow,inv_pow,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_left (sq_nonneg _) p ?_
  exact (Real.sq_sqrt p.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)

omit [MeasurableSpace F] [BorelSpace F] in
theorem offAxis_sq (g z : F) (p : ‖y‖ ≤ 1) :
    ⟪offAxis g y,z⟫^2 ≤ 2*⟪y,z⟫^2 + 2*(⟪z,g⟫^2/dR F) := by
  let w := radial (√(dR F)) g
  have q : |⟪y,w⟫| ≤ 1 := (inner_estimate _ (radial_small
    (Real.sqrt_pos.mpr (dR_pos (E := F))) g)).trans p
  have h : (⟪y,w⟫*⟪w,z⟫)^2 ≤ ⟪z,g⟫^2/dR F := by
    rw [mul_pow,← sq_abs ⟪y,w⟫]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) q)).trans (radial_sq _ _)
  change ⟪y-⟪y,w⟫ • w,z⟫^2 ≤ _
  rw [inner_sub_left,real_inner_smul_left]
  linarith only [h,sq_nonneg (⟪y,z⟫+⟪y,w⟫*⟪w,z⟫)]

def transverse (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  offAxis g (fieldAt ν L x M g)

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_le (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g : F) :
    ‖transverse ν L x M g‖ ≤ 1 :=
  (offAxis_small _ _).trans (response_le _ _ _ _ p)

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_cont (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (transverse ν L x M) :=
  offAxis_cont (field_fit ν lp p M).1

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_sq (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g z : F) :
    ⟪transverse ν L x M g,z⟫^2 ≤
      2*⟪matrixAt ν L x M g,dyad z⟫ + 2*(⟪z,g⟫^2/dR F) :=
  (offAxis_sq g z (response_le ν L M (reward L g) p)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bary_sq _ _ _) (by norm_num)) le_rfl)

end Sketch
end BGT.Gap.Power.Rotations
