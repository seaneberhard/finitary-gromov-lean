/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BasisAverage

/-! A single-input test on the small space. The cap directions can be specified by an arbitrary finite list. Both the input basis and its exceptional indices must be chosen before this list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 600001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

def Allowed (big : 600001 ≤ t) (k n : ℕ) : Prop :=
  n ≤ testLength t ∧ 2*(n:ℝ)*(weak big).δ k ≤ testError t/2 ∧
    (n:ℝ)*(tower t 3600)⁻¹ ≤ testError t/2

variable [DecidableEq (Rot F)]

def Disperses (big : 600001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (x : F) : Prop :=
  ∀ (A : Type) (c : Finset A) (z : A → F), (∀ i ∈ c, ‖z i‖ ≤ 1) →
    ∃ n : ℕ, Allowed big k n ∧ ∃ S ∈ P^n,
      ∃ d : Finset A, testFactor t^2*d.card ≤ c.card ∧
        ∀ i ∈ c, testBias t/8 ≤ ⟪S x,z i⟫ → i ∈ d

def BasisDisperses (big : 600001 ≤ t) (k : ℕ) (P : Finset (Rot F)) : Prop :=
  ∃ (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) (M : Finset (Fin (finrank ℝ F))),
    (M.card:ℝ) ≤ dR F*(testBias t/16) ∧ ∀ i ∉ M, Disperses big k P (b i)

def capAxis (L : F →ₗᵢ[ℝ] E) (x : F) (V : Rot E) : F :=
  adjoint (restrictOp L V) x

omit [DecidableEq (Rot F)] in
theorem capAxis_bound (L : F →ₗᵢ[ℝ] E) (p : ‖x‖ = 1) (V : Rot E) :
    ‖capAxis L x V‖ ≤ 1 := by
  refine ((adjoint (restrictOp L V)).le_opNorm x).trans ?_
  rw [adjoint.norm_map,p,mul_one]
  exact restrictOp_small _ _

omit [DecidableEq (Rot F)] in
theorem pass_axis (big : 600001 ≤ t) (h : Pass t L x (H*U) Z) (p : ‖x‖ = 1)
    (e : ‖U (L x)-L (S x)‖ ≤ testError t/2) :
    testBias t/8 ≤ ⟪S x,capAxis L x (Z*H)⟫ := by
  rw [capAxis,adjoint_inner_right,restrictOp_inner]
  unfold Pass at h
  rw [← mul_assoc] at h
  change testBias t/4 ≤ ⟪(Z*H) (U (L x)),L x⟫ at h
  have a := norm_inner_le_norm (𝕜 := ℝ)
    ((Z*H) (U (L x))-(Z*H) (L (S x))) (L x)
  rw [L.norm_map,p,mul_one,← map_sub (Z*H),LinearIsometryEquiv.norm_map,
    map_sub,inner_sub_left,Real.norm_eq_abs] at a
  have b : 4*testError t ≤ testBias t :=
    invPower_gain big (by decide) (by norm_num)
  linarith only [h,(abs_le.mp (a.trans e)).2,b]

end Sketch
end BGT.Gap.Power.Rotations
