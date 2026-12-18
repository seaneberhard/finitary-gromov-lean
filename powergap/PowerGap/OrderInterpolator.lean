/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TupleKernel
public import PowerGap.KernelInverse

/-! A single polynomial detects all short orders on tuples, including approximate roots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} [Fintype C] {M m H : ℕ} {b : ℝ}

def interpolateAt (M m : ℕ) {S : Finset (C → ℂ)} (c : S → ℂ) (x : C → ℂ) : ℂ :=
  ∑ z : S, c z * kernel (128*M) m z.val x

structure Interpolator (M m H : ℕ) (b : ℝ) (C : Type) [Fintype C] where
  S : Finset (C → ℂ)
  c : S → ℂ
  mass : (∑ z, ‖c z‖) ≤ b
  centers : Centers H M S
  length : 0 < M
  one : interpolateAt M m c 1 = 1
  vanish : ∀ r, 2 ≤ r → r ≤ M → ∀ x, Good H r x →
    ∃ y ∈ S, interpolateAt M m c y = 0 ∧ ∀ i, ‖x i-y i‖ ≤ 32/H

theorem interpolator_exists (C : Type) [Fintype C] (h : 128 ≤ H) (p : 0 < M)
    (bp : 0 < b) (small : b * (binCount M (Fintype.card C) * (1/2:ℝ)^m) ≤ b-1) :
    Nonempty (Interpolator M m H b C) := by
  obtain ⟨S,v,cover⟩ := get_centers C h p
  let K := fun i j : S => kernel (128*M) m i.val j.val
  have diag (i : S) : K i i = 1 :=
    kernel_one (by positivity) (v.unit _ i.property) _
  have off (i j : S) (ne : i ≠ j) : ‖K i j‖ ≤ (1/2:ℝ)^m :=
    kernel_small p (v.unit _ i.property) (v.unit _ j.property)
      (v.apart j.property i.property (fun e => ne (Subtype.ext e.symm))) m
  let a : S := ⟨1,v.one⟩
  have cap : b * (Fintype.card S * (1/2:ℝ)^m) ≤ b-1 := by
    rw [Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr v.bound) (by positivity)) bp.le).trans small
  obtain ⟨c,mass,test⟩ := interpolate diag off (by positivity) a bp cap
  refine ⟨⟨S,c,mass,v,p,?_,?_⟩⟩
  · exact (test a).trans (ite_eq_left rfl)
  intro r lo hi x gx
  obtain ⟨y,hy,ne,g⟩ := cover r lo hi x gx
  refine ⟨y,hy,?_,g⟩
  exact (test ⟨y,hy⟩).trans (ite_eq_right (fun e => ne (congrArg Subtype.val e)))

namespace Interpolator

variable (f : Interpolator M m H b C)

def eval (x : C → ℂ) := interpolateAt M m f.c x

theorem exact_one : f.eval 1 = 1 := f.one

theorem bound (x : C → ℂ) (unit : ∀ i, ‖x i‖ = 1) : ‖f.eval x‖ ≤ b := by
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans f.mass)
  intro z _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bound lp
    (f.centers.unit _ z.property) unit m)

theorem close {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M) {x : C → ℂ} (g : Good H r x) :
    ‖f.eval x‖ ≤ b * (m * (Fintype.card C * (((128*M:ℕ):ℝ)*(32/H)))) := by
  obtain ⟨y,hy,e,d⟩ := f.vanish r lo hi x g
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  change ‖interpolateAt M m f.c x‖ ≤ _
  rw [← sub_zero (interpolateAt M m f.c x),← e,interpolateAt,interpolateAt,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f.mass (by positivity))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro z _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_lip lp (f.centers.unit _ z.property)
    g.unit (f.centers.unit _ hy) d m) (norm_nonneg _)

end Interpolator

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
