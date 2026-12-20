/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RecordedControl

/-! A record on a small subspace bounds the covering number at the required fixed diameter. -/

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

theorem control_budget (big : 6000001 ≤ t) {d m : ℕ}
    (_a : d ≤ t^300000) (p : m ≤ t^293590) :
    (t^4+3)*(m*d) ≤ d*t^293595 := by
  have g : 3 ≤ t^4 := by exact le_trans (by omega : 3 ≤ t) (Nat.le_self_pow (by decide) t)
  have b := (Nat.add_le_add_left g (t^4)).trans (power_add (k := 5) (by omega) (by decide) (by decide))
  calc
    _ = d*((t^4+3)*m) := by ring
    _ ≤ d*(t^5*t^293590) := Nat.mul_le_mul_left _ (Nat.mul_le_mul b p)
    _ = _ := by rw [← pow_add]

theorem relative_record (r : ‖Rotations.columns W U-Rotations.columns W V‖ ≤ ε) :
    ‖(op (U⁻¹*V)-1)*W.starProjection‖ ≤ ε := by
  rw [← op_left U,← mul_assoc,mul_sub,mul_one,← map_mul op,mul_inv_cancel_left]
  rw [← neg_sub (op U) (op V),neg_mul,norm_neg]
  exact columns_projected r

theorem controlled_price [DecidableEq (Rot F)] (big : 6000001 ≤ t)
    (a : finrank ℝ F ≤ t^300000) (p : finrank ℝ W ≤ t^293590) (z : 1/10000 ≤ ρ)
    (u₀ : ∀ V ∈ relatives u B, ‖(op V-1)*W.starProjection‖ ≤ (tower t 4)⁻¹ →
      ‖op V-1‖ ≤ 1/10000) :
    price u B ρ ≤ 2^(finrank ℝ F*t^293595) := by
  obtain ⟨c,d,l⟩ := realization u (fun i => Rotations.columns W (B i)) ((tower t 4)⁻¹)
  have e := (d.trans (columns_cost W u B (t^4))).trans
    (Nat.pow_le_pow_right (by decide) (control_budget big a p))
  refine cells.bound ⟨c,e,fun i hi j hj ne same => ?_⟩
  have m : (B i)⁻¹*B j ∈ relatives u B :=
    mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  have r := u₀ _ m (relative_record (l _ hi _ hj ne same))
  rw [← op_left (B i),mul_sub,mul_one,← map_mul op,mul_inv_cancel_left,norm_sub_rev] at r
  exact r.trans z

end Sketch
end BGT.Gap.Power.Rotations
