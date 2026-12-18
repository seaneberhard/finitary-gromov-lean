/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleSums

/-! A long string of almost maximal moments forces all but a few phases into one short arc. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {x y : ℂ} {H : ℕ} {ε : ℝ}

def deficit (H : ℕ) (x y : ℂ) := ∑ j ∈ range H, (1 - ((x * conj y)^j).re)

theorem deficit_nonneg (a : ‖x‖ = 1) (b : ‖y‖ = 1) (H : ℕ) :
    0 ≤ deficit H x y := by
  apply sum_nonneg
  intro j _
  exact sub_nonneg.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (by rw [norm_pow,unit_mul a b,one_pow])))

theorem deficit_far (a : ‖x‖ = 1) (b : ‖y‖ = 1) (pos : 0 < H) (h : 4/H < ‖x-y‖) :
    (H : ℝ)/2 ≤ deficit H x y := by
  have pp : (0:ℝ) < H := by positivity
  have r := (div_lt_iff₀ pp).mp h
  have n : 0 < ‖x-y‖ := lt_trans (by positivity) h
  have u := sum_bound (unit_mul a b) H
  rw [shift b] at u
  have v : ‖∑ j ∈ range H, (x*conj y)^j‖ ≤ H/2 := by
    apply le_of_mul_le_mul_right _ n
    linarith only [r,u]
  rw [deficit,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Complex.re_sum]
  linarith only [(le_abs_self _).trans ((Complex.abs_re_le_norm _).trans v)]

theorem pair_deficit (f : B → ℂ) (u : ∀ i, ‖f i‖ = 1)
    (h : Fintype.card B - ‖∑ i, f i‖ ≤ Fintype.card B * ε^2) :
    (∑ i, ∑ j, (1 - (f i * conj (f j)).re)) ≤
      2 * (Fintype.card B : ℝ)^2 * ε^2 := by
  have a : (∑ i, ∑ j, (f i * conj (f j)).re) = ‖∑ i, f i‖^2 := by
    simp_rw [← Complex.re_sum]
    simp only [← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [sum_sub_distrib]
  rw [a,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have b := norm_sum_le (univ : Finset B) f
  simp [u] at b
  have c := mul_le_mul h (show (Fintype.card B : ℝ) + ‖∑ i, f i‖ ≤
    2*Fintype.card B by linarith only [b]) (by positivity) (by positivity)
  linarith only [c]

theorem total_deficit (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2) :
    ∑ i, ∑ l, deficit H (z i) (z l) ≤
      H * (2 * (Fintype.card B : ℝ)^2 * ε^2) := by
  have g := sum_le_sum (s := range H) (fun j hj => pair_deficit (fun i => (z i)^j)
    (by intro i; rw [norm_pow,u,one_pow]) (h j (mem_range.mp hj)))
  rw [sum_const,card_range,nsmul_eq_mul] at g
  simp only [deficit,mul_pow,← map_pow]
  simp_rw [show ∀ i, (∑ l, ∑ j ∈ range H, (1 - ((z i)^j * conj ((z l)^j)).re)) =
    ∑ j ∈ range H, ∑ l, (1 - ((z i)^j * conj ((z l)^j)).re) from fun _ => sum_comm]
  rw [sum_comm]
  exact g

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
