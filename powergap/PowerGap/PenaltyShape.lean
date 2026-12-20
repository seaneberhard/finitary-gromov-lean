/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrthoIsotropy

/-! At the fixed point the averaged second moment has Hilbert-Schmidt distance at most two over the dimension from the normalized identity. -/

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

theorem balance_distance {d : ℝ} (dp : 0 < d) (large : d^3 ≤ L)
    (j c : E) (sz : ‖j‖^2 = d) (tr : ⟪c,j⟫ = 1)
    (upper : ⟪c,L • c⟫ ≤ ⟪j,L • c⟫ / d + 2*d) :
    ‖c-d⁻¹ • j‖ ≤ 2/d := by
  have lp : 0 < L := (pow_pos dp _).trans_le large
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm c j,tr,mul_one] at upper
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,real_inner_smul_right,tr,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sz]
  have v : ‖c‖^2 ≤ d⁻¹+2/d^2 := by
    apply le_of_mul_le_mul_left _ lp
    refine upper.trans ?_
    rw [mul_add,← div_eq_mul_inv]
    apply add_le_add le_rfl
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [large]
  field_simp at v ⊢
  linarith only [v]

variable [Nontrivial F]

theorem mixture_shape (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M) :
    ‖mixture e ν L M-(dR F)⁻¹ • vec (1 : F →L[ℝ] F)‖ ≤ 2/dR F := by
  refine balance_distance dR_pos large _ _ vec_id_sq (mixture_id e ν lp M) ?_
  have a : L • mixture e ν L M = M := fix
  rw [a]
  exact mixture_upper e ν lp M

theorem balance_axis {d : ℝ} (c j z : E)
    (near : ‖c-d⁻¹ • j‖ ≤ 2/d) (p : ‖z‖ ≤ 1) (ev : ⟪z,j⟫ = 1) :
    ⟪c,z⟫ ≤ 3/d := by
  have h := (le_abs_self _).trans ((inner_estimate _ p).trans near)
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm z j,ev,mul_one] at h
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem mixture_axis (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (p : ‖z‖ = 1) : ⟪mixture e ν L M,dyad z⟫ ≤ 3/dR F :=
  balance_axis _ _ _ (mixture_shape e lp large fix) (dyad_le p.le)
    ((dyad_id _).trans (by rw [p,one_pow]))

end Sketch
end BGT.Gap.Power.Rotations
