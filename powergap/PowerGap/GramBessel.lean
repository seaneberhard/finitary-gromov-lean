/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramRow

/-! A Bessel bound for contractions sharing a single specified index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

theorem compress_energy (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) :
    energy (compress M i j T) = energy (traceAt M i j T) / (Fintype.card D:ℝ)^2 := by
  simp only [energy,compress,LinearMap.coe_mk,AddHom.coe_mk,div_pow,sum_div]

theorem compress_bessel [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : (I → D) → ℝ) :
    ∑ j ∈ s, energy (compress M i j T) ≤ (u+s.card*r)*energy T := by
  let X := fun j => traceAt M i j T
  let Y := fun x => ∑ j ∈ s, term M i j (X j) x
  let C := ∑ j ∈ s, energy (X j)
  have diff (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  have z (j) (hj : j ∈ s) := ignores_trace M (diff j hj) T
  have p := term_sum out M rp price cost X z
  have d : (Fintype.card D:ℝ)^2 * (∑ x, T x*Y x) = C := by
    unfold Y C
    simp_rw [mul_sum (s := s)]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [trace_dual (diff j hj) (z j hj).1 (z j hj).2]
    simp only [energy,X,sq]
  have e := sum_mul_sq_le_sq_mul_sq univ T Y
  change _ ≤ energy T * energy Y at e
  let a := (Fintype.card D:ℝ)^2
  have m : C^2 ≤ a*energy T*((u+s.card*r)*C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (mul_nonneg (by unfold a; positivity) (ep _)))
    change C^2 ≤ a*energy T*(a*energy Y)
    calc
      _ = (a * (∑ x, T x*Y x))^2 := congrArg (·^2) d.symm
      _ ≤ _ := by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left e (sq_nonneg a)).trans_eq (by ring)
  simp only [compress_energy,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  change C ≤ _*a
  have ap' : 0 ≤ a := sq_nonneg _
  rcases (sum_nonneg (s := s) fun j _ => ep (X j)).eq_or_lt with q|q
  · change 0 = C at q
    rw [← q]
    exact mul_nonneg (mul_nonneg (add_nonneg ((ap M).trans price)
      (mul_nonneg (by positivity) rp)) (ep _)) ap'
  apply le_of_mul_le_mul_right _ q
  linarith only [m]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
