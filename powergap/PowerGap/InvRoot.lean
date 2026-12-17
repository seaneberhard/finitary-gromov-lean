/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalOps

/-! Inverse square root above a cut, set to zero on the lower spectrum. A single gap parameter controls both the norm and the Lipschitz constant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {x y g : ℝ}

theorem lower_sqrt (p : 0 < g) (small : g ≤ 1) (h : g ≤ x) : g ≤ √x := by
  have step : g^2 ≤ x := (sq g).le.trans ((mul_le_of_le_one_right p.le small).trans h)
  exact Real.le_sqrt_of_sq_le step

theorem inv_root_lip (p : 0 < g) (small : g ≤ 1) (a : g ≤ x) (b : g ≤ y) :
    |(√x)⁻¹-(√y)⁻¹| ≤ (g^3)⁻¹ * |x-y| := by
  have xg := lower_sqrt p small a
  have yg := lower_sqrt p small b
  have xp := p.trans_le xg
  have yp := p.trans_le yg
  have eq : |(√x)⁻¹-(√y)⁻¹| = |√x-√y| / (√x*√y) := by
    rw [abs_sub_comm,show (√y)⁻¹-(√x)⁻¹ = (√x-√y)/(√x*√y) by field_simp,
      abs_div,abs_of_pos (mul_pos xp yp)]
  have dif : |x-y| = |√x-√y| * (√x+√y) := by
    rw [← abs_of_pos (add_pos xp yp),← abs_mul,mul_comm,← sq_sub_sq,
      Real.sq_sqrt (p.le.trans a),Real.sq_sqrt (p.le.trans b)]
  rw [eq,dif,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [pow_succ',sq]
    exact mul_le_mul (by linarith : g ≤ √x+√y) (mul_le_mul xg yg p.le xp.le)
      (by positivity) (by positivity)) (abs_nonneg _)

theorem one_side_root (p : 0 < g) (small : g ≤ 1) (a : g ≤ x) (apart : g ≤ |x-y|) :
    |(√x)⁻¹| ≤ (g^3)⁻¹*|x-y| := by
  have e := lower_sqrt p small a
  have xp := p.trans_le e
  rw [abs_of_pos (by positivity : 0 < (√x)⁻¹),← div_eq_inv_mul,← one_div,
    div_le_div_iff₀ xp (by positivity),one_mul]
  exact (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg g) small :
    g^3 ≤ g^2).trans (by rw [sq]; exact mul_le_mul apart e p.le (abs_nonneg _))

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {a : ι → ℝ}

def roots (s : Finset ι) (a : ι → ℝ) (i : ι) :=
  if i ∈ s then (√(a i))⁻¹ else 0

theorem roots_lip (p : 0 < g) (small : g ≤ 1) (h : Separated s a g)
    (lo : ∀ i ∈ s, g ≤ a i) (i j : ι) :
    |roots s a i-roots s a j| ≤ (g^3)⁻¹ * |a i-a j| := by
  unfold roots
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · rw [ite_eq_left hi,ite_eq_left hj]
    exact inv_root_lip p small (lo _ hi) (lo _ hj)
  · rw [ite_eq_left hi,ite_eq_right hj,sub_zero]
    exact one_side_root p small (lo _ hi) (h _ hi _ hj)
  · rw [ite_eq_right hi,ite_eq_left hj,zero_sub,abs_neg,abs_sub_comm]
    exact one_side_root p small (lo _ hj) (h _ hj _ hi)
  · rw [ite_eq_right hi,ite_eq_right hj,sub_zero,abs_zero]
    positivity

theorem roots_bound (p : 0 < g) (small : g ≤ 1) (lo : ∀ i ∈ s, g ≤ a i) (i : ι) :
    |roots s a i| ≤ g⁻¹ := by
  unfold roots
  split
  next hi =>
    have e := lower_sqrt p small (lo i hi)
    rw [abs_of_nonneg (inv_nonneg.mpr (p.le.trans e))]
    exact (inv_le_inv₀ (p.trans_le e) p).mpr e
  next => rw [abs_zero]; positivity

end BGT.Gap.Power.Rotations
