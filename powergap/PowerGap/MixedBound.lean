/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedCell

/-! The positive mixed covariance has small operator norm throughout the residual obstruction. -/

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

variable [Nontrivial F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

theorem Selected.mixed_op (h : Selected big k u B ν x M T) :
    ‖mat (mixed (kept ν t x M T))‖ ≤ invPower t 12918 := by
  let f := kept ν t x M T
  have c : Continuous f := h.smooth.cont
  have b : ∀ g, ‖f g‖ ≤ 1 := h.smooth.bound
  have fixed : Fixed (relatives u B) (fun V => adRot V) (mat (mixed f)) (slack big k 105) :=
    fun V hv => (mixed_fixed c b (h.smooth.rot V hv)).trans (mixed_margin big k h.family.dim)
  have dim : finrank ℝ (F ⊗[ℝ] F) ≤ t^600000 := by
    rw [finrank_tensorProduct]
    exact (Nat.mul_le_mul h.family.dim h.family.dim).trans_eq (pow_add t 300000 300000).symm
  by_contra! bad
  have l := lt_of_le_of_lt (mixed_threshold big dim) bad
  obtain ⟨Q,z,n,d,m,p,r⟩ := upper_witness (mixed_symmetric c b) (mixed_pos c b) fixed
    (inv_pos.mpr (tower_pos t 5)) (invPower_pos big 12919).le l
  rw [vec_mat] at n
  have a := mixed_rank big (n.trans h.mixed_size)
  have w : Fixed (relatives u B) (fun V => adRot V) Q.starProjection (slack big k 106) :=
    fun V hv => (d V hv).trans (mixed_cut_error big k dim)
  exact r.not_ge ((h.mixed_cell a w m p).trans (by
    linarith only [invPower_gain big (by decide : 12919 < 12920)
      (by norm_num : (1:ℝ) ≤ 6000001)]))

end Sketch
end BGT.Gap.Power.Rotations
