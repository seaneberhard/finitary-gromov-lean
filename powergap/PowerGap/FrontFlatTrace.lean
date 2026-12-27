/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignCriterion

/-! Flatness bounds the trace on any small collection of basis vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}


theorem trace_little (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤ (u.card:ℝ)*‖mat (raw x)‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have r := (real_inner_le_norm (mat (raw x) (f i)) (f i)).trans
    (mul_le_mul_of_nonneg_right ((mat (raw x)).le_opNorm (f i)) (norm_nonneg _))
  simpa only [f.orthonormal.norm_eq_one,mul_one] using r

theorem flat_spread (mass : 1/2 ≤ ∑ i, ‖x i‖^2)
    (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/4) : Spread r (mat (raw x)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass]

theorem trace_shift (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x y : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤
      2*(∑ i ∈ u, ⟪mat (raw y) (f i),f i⟫)+2*∑ j, ‖x j-y j‖^2 := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    ⟪mat (raw (fun j => x j-y j)) (f i),f i⟫) (subset_univ u)
      (fun i _ _ => by rw [raw_energy]; exact sum_nonneg fun _ _ => sq_nonneg _)
  rw [raw_total] at a
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [raw_energy,raw_energy,raw_energy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [inner_sub_left]
  nlinarith only [sq_nonneg (⟪x j,f i⟫ - 2*⟪y j,f i⟫)]

end Front
end BGT.Gap.Power.Rotations
