/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassFrame
public import PowerGap.FrontTwentySeventhMassTravel
public import PowerGap.FrontTwentySeventhMassSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Control the fourth moment after grouping, by orthogonality of the discarded part. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

theorem split_inner (H₀ : Submodule ℝ E) (x y : E) :
    ⟪x,y⟫ = ⟪H₀ᗮ.starProjection x,H₀ᗮ.starProjection y⟫ +
      ⟪H₀.starProjection x,H₀.starProjection y⟫ := by
  rw [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (proj_mem _ _),
    inner_starProjection_left_eq_right (K:=H₀),
    starProjection_eq_self_iff.mpr (proj_mem _ _),
    starProjection_orthogonal_val, inner_sub_right, sub_add_cancel]

omit [Fintype B₀] in
theorem grouped_split (H₀ : Submodule ℝ E) (z : B₀ × C₀ → E) (i j : B₀) :
    ⟪groupedRows z j,groupedRows z i⟫ =
      ⟪groupedRows (H₀ᗮ.starProjection ∘ z) j,groupedRows (H₀ᗮ.starProjection ∘ z) i⟫ +
      ⟪groupedRows (H₀.starProjection ∘ z) j,groupedRows (H₀.starProjection ∘ z) i⟫ := by
  simp only [groupedRows, PiLp.inner_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => split_inner _ _ _

theorem grouped_cost (z : B₀ × C₀ → E) :
    ‖raw (groupedRows z)‖^2 ≤ (∑ j, ‖z j‖^2)^2 := by
  have e : ∑ i, ‖groupedRows z i‖^2 = ∑ j, ‖z j‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [← real_inner_self_eq_norm_sq,groupedRows,PiLp.inner_apply]
  rw [raw_gram,← e,sq (∑ i, ‖groupedRows z i‖^2),sum_mul_sum,sum_comm]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sq_inner_bound _ _

theorem grouped_trim (H₀ : Submodule ℝ E) (z : B₀ × C₀ → E) :
    ‖raw (groupedRows z)‖^2 ≤
      2*((Fintype.card C₀:ℝ)*‖raw (H₀ᗮ.starProjection ∘ z)‖^2) +
      2*(∑ j, ‖H₀.starProjection (z j)‖^2)^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (trace_loss (H₀ᗮ.starProjection ∘ z)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (grouped_cost (H₀.starProjection ∘ z)) (by norm_num)))
  change _ ≤ 2*‖raw (groupedRows (H₀ᗮ.starProjection ∘ z))‖^2 +
    2*‖raw (groupedRows (H₀.starProjection ∘ z))‖^2
  simp only [raw_gram, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [grouped_split H₀ z]
  exact (show ∀ r s : ℝ, (r+s)^2 ≤ 2*r^2 + 2*s^2 from
    fun r s => by nlinarith only [sq_nonneg (r-s)]) _ _

end

/-! Compare two high spectral subspaces through the energy left after the second projection. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ r₂ : Finset ι} {y : A₀ → E}

theorem low_diagonal (d : Diagonal f (mat (raw y)) l) {i : ι} (h : i ∉ r₂) :
    l i ≤ ‖mat (raw ((axis f r₂)ᗮ.starProjection ∘ y)) (f i)‖ := by
  classical
  have e : (axis f r₂)ᗮ.starProjection (f i) = f i := by
    rw [starProjection_orthogonal_val,axis_proj,ite_eq_right h,zero_smul,sub_zero]
  have v := real_inner_le_norm (mat (raw ((axis f r₂)ᗮ.starProjection ∘ y)) (f i)) (f i)
  rw [raw_energy,f.orthonormal.norm_eq_one,mul_one] at v
  refine le_trans ?_ v
  rw [← diag_entry d,raw_energy]
  simp only [Function.comp_apply,inner_starProjection_left_eq_right,e,le_refl]

theorem axis_step (d : Diagonal f (mat (raw y)) l)
    (high : ∀ i ∈ r₁, a < l i) (p : 0 ≤ a) (r₂ : Finset ι) :
    a*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤
      a*(∑ j, ‖(axis f r₂).starProjection (y j)‖^2) +
      ‖raw ((axis f r₂)ᗮ.starProjection ∘ y)‖^2 := by
  classical
  rw [axis_trace d,axis_trace d,pair_norm f]
  have e (r : Finset ι) : ∑ i ∈ r, l i = ∑ i, if i ∈ r then l i else 0 := by
    rw [← sum_filter]
    simp
  rw [e r₁,e r₂,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ l i := by rw [← diag_entry d,raw_energy]; positivity
  by_cases h : i ∈ r₁
  · rw [ite_eq_left h]
    by_cases u : i ∈ r₂
    · rw [ite_eq_left u]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [ite_eq_right u,mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right (high i h).le nn).trans
      ((sq (l i)).ge.trans (pow_le_pow_left₀ nn (low_diagonal d u) 2))
  rw [ite_eq_right h,mul_zero]
  exact add_nonneg (mul_nonneg p (ite_nonneg nn le_rfl)) (sq_nonneg _)

end

/-! Sum the mass of the discarded spectral bands over a geometric sequence of thresholds. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : A₀ → E} {r₀ d : ℝ}

theorem dyadic_tail (diag : Diagonal f (mat (raw y)) l)
    (bp : 0 < b) (dp : 0 < d) (rp : 0 < r₀)
    (small : 16*d*‖raw y‖^2 ≤ r₀)
    (upper : ∀ w : ℝ, b ≤ w → w ≤ 2 → ∃ r₂ : Finset ι,
      (∀ i ∈ r₂, 2*w/d < l i) ∧ 16*d*‖raw ((axis f r₂)ᗮ.starProjection ∘ y)‖^2 ≤ r₀*w^2)
    (n : ℕ) {c : ℝ} (lo : b ≤ c) (hi : c ≤ 2) (top : 1 ≤ 2^n*c)
    (r₁ : Finset ι) (high : ∀ i ∈ r₁, 2*c/d < l i) :
    8*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤ r₀*(3-c) := by
  have first {w : ℝ} (p : 1 ≤ w) (q : w ≤ 2) (r : Finset ι)
      (hr : ∀ i ∈ r, 2*w/d < l i) :
      8*(∑ j, ‖(axis f r).starProjection (y j)‖^2) ≤ r₀*(3-w) := by
    have v := axis_cost diag hr (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ dp] at v
    have h := mul_le_mul_of_nonneg_right p
      (by positivity : 0 ≤ ∑ j, ‖(axis f r).starProjection (y j)‖^2)
    nlinarith only [v,small,h,rp,mul_le_mul_of_nonneg_left q rp.le]
  induction n generalizing c r₁ with
  | zero =>
    rw [pow_zero,one_mul] at top
    exact first top hi r₁ high
  | succ n ih =>
    by_cases p : 1 ≤ c
    · exact first p hi r₁ high
    have cp := bp.trans_le lo
    have l₀ : b ≤ 2*c := by linarith
    have h₀ : 2*c ≤ 2 := by linarith
    obtain ⟨s,h,j⟩ := upper (2*c) l₀ h₀
    rw [pow_succ,mul_assoc] at top
    have i := ih l₀ h₀ top s h
    have k := axis_step diag high (by positivity) s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at k
    have v := mul_le_mul_of_nonneg_left k dp.le
    rw [mul_add,mul_div_cancel₀ _ dp.ne',mul_div_cancel₀ _ dp.ne'] at v
    apply le_of_mul_le_mul_left _ cp
    nlinarith only [v,j,mul_le_mul_of_nonneg_left i cp.le]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
