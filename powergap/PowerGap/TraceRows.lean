/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseList
public import PowerGap.CoordinateRows

/-! Relative power traces have precisely the required real polynomial row degree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {I : Type} {f : I → Rot E} {W : Submodule ℝ (I → ℝ)}

theorem power_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (x y : E) : (fun i => ⟪op ((f i)^n) x,y⟫) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero,map_one,one_apply_eq_self]
    simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using
      ((1 : Submodule ℝ (I → ℝ)).smul_mem ⟪x,y⟫
        (Submodule.one_le.mp (le_refl (1 : Submodule ℝ (I → ℝ)))))
  | succ n ih =>
    have eq : (fun i => ⟪op ((f i)^(n+1)) x,y⟫) =
        ∑ j, (fun i => ⟪op (f i) x,d j⟫) * (fun i => ⟪op ((f i)^n) (d j),y⟫) := by
      ext i
      rw [Finset.sum_apply,pow_succ,map_mul,mul_apply_eq_comp,← adjoint_inner_right,
        ← d.sum_inner_mul_inner]
      simp only [Pi.mul_apply,adjoint_inner_right]
    rw [eq,pow_succ']
    exact (W*W^n).sum_mem (fun j _ => Submodule.mul_mem_mul (rows x (d j)) (ih (d j) y))

theorem tau_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (X : E →L[ℝ] E) : (fun i => tau (X * op ((f i)^n))) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  have eq : (fun i => tau (X * op ((f i)^n))) =
      (dR E)⁻¹ • ∑ j, (fun i => ⟪op ((f i)^n) (d j),adjoint X (d j)⟫) := by
    ext i
    rw [tau_eq,realTr_basis d,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    simp only [mul_apply_eq_comp,adjoint_inner_right]
  rw [eq]
  exact (W^n).smul_mem _ ((W^n).sum_mem fun _ _ => power_row rows n _ _)

theorem trace_degree (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (J : E →L[ℝ] E) : Degree W n (fun i => rotTrace J ((f i)^n)) := by
  refine ⟨?_,tau_row rows n (adjoint J)⟩
  simpa only [one_mul,rotTrace,ctau] using tau_row rows n 1

theorem relative_powers (unit : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) {z : I → Labels E → ℂ} (v : ∀ i, Phases J (g⁻¹ * f i) (z i)) :
    PowerSums W z := by
  have e (x y : E) : (fun i => ⟪op (g⁻¹*f i) x,y⟫) ∈ W := by
    have w (i : I) : ⟪op (g⁻¹*f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
      rw [map_mul,← adjoint_inner_left,counit]
      rfl
    simp_rw [w]
    exact rows x (op g y)
  refine ⟨unit,fun i => (v i).unit,?_⟩
  intro n
  simp_rw [(v _).power n]
  exact (trace_degree (f := fun i => g⁻¹*f i) e n J).scale _

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
