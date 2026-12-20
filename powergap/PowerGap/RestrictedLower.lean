/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualRank

/-! On the remaining subspace, only a small number of singular directions can lose the lower bound for the projected moment. -/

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

variable [Nontrivial F]

theorem Selected.residual_lower (s : Selected big k u B ν x M T) {j : ℕ}
    (up : j ≤ 4950) (h : H ≤ Tᗮ)
    (e : ‖N-moment (projected H (kept ν t x M T))‖^2 ≤ invPower t (302000+j)) :
    ∃ Q : Submodule ℝ F, (finrank ℝ Q:ℝ) ≤ dR F*invPower t (j+1650) ∧
      ∀ z ∈ H ⊓ Qᗮ, invPower t 300005*‖z‖^2 ≤ ⟪N,dyad z⟫ := by
  have low : power t 293598 ≤ dR F := Nat.cast_le.mpr s.family.rank
  have dim : dR F ≤ power t 300000 := Nat.cast_le.mpr s.family.dim
  obtain ⟨n,small,r⟩ := subspace_floor big up low dim
  obtain ⟨Q,d,b⟩ := small_singular (X := mat (N-moment (projected H (kept ν t x M T))))
    (k := n) (div_pos (invPower_pos big 5) (dR_pos (E := F)))
    (by rw [← vec_square,vec_mat]; exact e.trans r)
  refine ⟨Q,(Nat.cast_le.mpr d).trans small,fun z hz => ?_⟩
  have g := (s.axis z).2
  rw [starProjection_eq_self_iff.mpr (h hz.1)] at g
  apply subspace_eigen big dR_pos dim (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (subspace_margin big dR_pos dim s.energy)
    (sq_nonneg _)).trans (g.trans ?_)
  have u := small_perturbation b hz.2
  rw [moment_project H s.smooth.cont s.smooth.bound,starProjection_eq_self_iff.mpr hz.1] at u
  exact u

end Sketch
end BGT.Gap.Power.Rotations
