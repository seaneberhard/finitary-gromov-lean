/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ControlPrice

/-! If a signed sample approximates a well-spread moment, the relative rotations of an approximately equivariant field have a small fixed-scale cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct Submodule ContinuousLinearMap
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {t k : ℕ} {big : 6000001 ≤ t} {T Q W : Submodule ℝ F} {N M : F ⊗[ℝ] F}
  {ε : ℝ} {f : F → F} {V U : Rot F} {x y z g : F}

variable {Y : Finset (Rot F)} {D : F →L[ℝ] F}

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (b : OrthonormalBasis I ℝ X)
  {P : F ⊗[ℝ] X}

variable {A : Type} [Finite A] {u : Finset A} {B : A → Rot F} {ρ : ℝ}

theorem record_rank (big : 6000001 ≤ t) (cut : finrank ℝ T ≤ 2*t^280668)
    (d : finrank ℝ Q ≤ t^293588) (a : finrank ℝ X ≤ t^293589) (P : F ⊗[ℝ] X) :
    finrank ℝ ↥(T ⊔ Q ⊔ LinearMap.range (mat P).toLinearMap) ≤ t^293590 := by
  have u := finrank_sup_add_finrank_inf_eq T Q
  have v := finrank_sup_add_finrank_inf_eq (T ⊔ Q) (LinearMap.range (mat P).toLinearMap)
  have l := (LinearMap.finrank_range_le (mat P).toLinearMap).trans a
  have tp : 0 < t := by omega
  have h := Nat.pow_le_pow_right tp (by decide : 280668 ≤ 293589)
  have j := Nat.pow_le_pow_right tp (by decide : 293588 ≤ 293589)
  have w : 4*t^293589 ≤ t^293590 := by
    rw [pow_succ' t 293589]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem SmoothField.sample_price [DecidableEq (Rot F)] (h : SmoothField big k (relatives u B) f)
    (a : finrank ℝ F ≤ t^300000) (v : k*t^280668 < t^300000) (r : 1/10000 ≤ ρ)
    (cut : finrank ℝ T ≤ 2*t^280668) (nc : Fintype.card I = t^293589)
    {y : ℝ} (hy : 1 ≤ y) (l : ∀ z ∈ Tᗮ, y*invPower t 300004*‖z‖^2 ≤ ⟪M,dyad z⟫)
    (p : ‖P‖ ≤ power t 300000)
    (e : ‖signedSample b (outerField f) P-M‖^2 ≤ y^2*invPower t 306425) :
    price u B ρ ≤ 2^(finrank ℝ F*t^293595) := by
  obtain ⟨Q,d,c⟩ := sample_lower big hy e l
  have m := record_rank big cut d ((finrank_eq_card_basis b.toBasis).trans nc).le P
  refine controlled_price big a m r fun V hv => h.control b v p le_sup_right ?_ hv
  exact fun z hz => c _ (orthogonal_le (le_sup_left.trans le_sup_left) hz)
    (orthogonal_le (le_sup_right.trans le_sup_left) hz)

end Sketch
end BGT.Gap.Power.Rotations
