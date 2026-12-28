/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwoScreens

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The trace eaten by a high spectral subspace is controlled by the squared norm. -/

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
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_energy (f : OrthonormalBasis ι ℝ E) (r₁ : Finset ι) (v : E) :
    ‖(axis f r₁).starProjection v‖^2 = ∑ i ∈ r₁, ⟪v,f i⟫^2 := by
  classical
  rw [← f.sum_sq_inner_left]
  rw [← sum_subset (s₁:=r₁) (s₂:=univ) (f:=fun i => ⟪(axis f r₁).starProjection v,f i⟫^2)
    (subset_univ _) (by
      intro i _ hi
      rw [inner_starProjection_left_eq_right,axis_proj,ite_eq_right hi,zero_smul]
      simp)]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_starProjection_left_eq_right,axis_proj,ite_eq_left hi,one_smul]

theorem axis_trace (d : Diagonal f (mat (raw y)) l) (r₁ : Finset ι) :
    ∑ j, ‖(axis f r₁).starProjection (y j)‖^2 = ∑ i ∈ r₁, l i := by
  simp_rw [axis_energy]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← raw_energy,diag_entry d]

theorem axis_cost (d : Diagonal f (mat (raw y)) l)
    (high : ∀ i ∈ r₁, a < l i) (p : 0 ≤ a) :
    a*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤ ‖raw y‖^2 := by
  rw [axis_trace d,pair_norm f,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r₁) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => ?_
  have u := p.trans_lt (high i hi)
  rw [d.eval,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_pos u,sq]
  exact mul_le_mul_of_nonneg_right (high i hi).le u.le

theorem axis_frame (d : Diagonal f (mat (raw y)) l)
    (lo : ∀ i ∉ r₁, l i ≤ a) (p : 0 ≤ a) :
    FrameBound ((axis f r₁)ᗮ.starProjection ∘ y) a := by
  intro x
  simp only [Function.comp_apply,inner_starProjection_left_eq_right]
  rw [← raw_energy]
  have e := low_quad d lo (proj_mem (axis f r₁)ᗮ x)
  exact e.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((axis f r₁)ᗮ.norm_starProjection_apply_le _) _) p)

end

/-! A spectral truncation reduces the covariance in every direction. -/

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
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_smaller (d : Diagonal f (mat (raw y)) l) (r₁ : Finset ι) (x : E) :
    ∑ j, ⟪(axis f r₁)ᗮ.starProjection (y j),x⟫^2 ≤ ∑ j, ⟪y j,x⟫^2 := by
  classical
  simp only [inner_starProjection_left_eq_right]
  rw [← raw_energy,← raw_energy,eval_quad d,eval_quad d]
  refine sum_le_sum fun i _ => ?_
  have p : 0 ≤ l i := by
    rw [← diag_entry d,raw_energy]
    exact sum_nonneg fun j _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ p
  rw [starProjection_orthogonal_val,inner_sub_right,← inner_starProjection_left_eq_right,axis_proj]
  split
  · rw [one_smul,sub_self]
    simpa using sq_nonneg ⟪f i,x⟫
  simp

end

/-! Spectral truncation preserves the support and both marginal bounds. -/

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
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_keep (d : Diagonal f (mat (raw y)) l) (hi : ∀ i ∈ r₁, 0 < l i)
    (supp : ∀ j, y j ∈ P) (j : A₀) : (axis f r₁)ᗮ.starProjection (y j) ∈ P := by
  have r : axis f r₁ ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,h⟩,rfl⟩
    have m : mat (raw y) ((l i)⁻¹ • f i) ∈ P := by
      rw [raw_at]
      exact P.sum_mem fun j _ => P.smul_mem _ (supp j)
    rw [map_smul,d.eval,inv_smul_smul₀ (hi _ h).ne'] at m
    exact m
  rw [starProjection_orthogonal_val]
  exact P.sub_mem (supp _) (r (proj_mem _ _))

theorem SliceFlat.trim {f : OrthonormalBasis ι ℝ (E ⊗[ℝ] E)} {y : A₀ → E ⊗[ℝ] E}
    (h : SliceFlat y a) (d : Diagonal f (mat (raw y)) l)
    (b₀ : OrthonormalBasis D₀ ℝ E) (r₁ : Finset ι) :
    SliceFlat ((axis f r₁)ᗮ.starProjection ∘ y) a := by
  refine ⟨fun x => le_trans ?_ (h.left x),fun x => le_trans ?_ (h.right x)⟩
  · simp only [Function.comp_apply,← b₀.sum_sq_inner_left,adjoint_inner_left]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simpa only [← mat_inner,real_inner_comm x] using axis_smaller d r₁ (x ⊗ₜ[ℝ] b₀ i)
  simp only [Function.comp_apply,← b₀.sum_sq_inner_left,mat_inner]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => axis_smaller d r₁ (b₀ i ⊗ₜ[ℝ] x)

end

/-! A quantitative spectral cut retains the correlation with the original list. -/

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
    {r₁ : Finset ι} {y : A₀ → E} {θ : ℝ}

theorem axis_gain (d : Diagonal f (mat (raw y)) l) (hi : ∀ i ∈ r₁, θ < l i)
    (tp : 0 < θ) (low : 2*‖raw y‖^2 ≤ θ*(∑ i, ‖y i‖^2)) :
    ∑ i, ‖y i‖^2 ≤ 2*(∑ i, ⟪y i,(axis f r₁)ᗮ.starProjection (y i)⟫) := by
  let H := axis f r₁
  have p : 2*(∑ i, ‖H.starProjection (y i)‖^2) ≤ ∑ i, ‖y i‖^2 := by
    apply le_of_mul_le_mul_left _ tp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (axis_cost d hi tp.le) (by norm_num : (0:ℝ) ≤ 2)).trans low
  have e (x : E) : ⟪x,Hᗮ.starProjection x⟫ = ‖x‖^2-‖H.starProjection x‖^2 := by
    rw [starProjection_orthogonal_val,inner_sub_right,real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq (H.starProjection x),inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (proj_mem _ _)]
  change _ ≤ 2*(∑ i, ⟪y i,Hᗮ.starProjection (y i)⟫)
  simp_rw [e,sum_sub_distrib]
  linarith only [p]

theorem cut_position {g : ℝ} (tp : 0 < θ) (gp : 0 < g)
    (d : Diagonal f (mat (raw y)) l) (en : ∑ i, ‖y i‖^2 ≤ 1)
    (q : θ+(Fintype.card ι:ℝ)*g ≤ a) :
    ∃ r₁, Separated r₁ l g ∧ (∀ i ∈ r₁, θ < l i) ∧ (∀ i ∉ r₁, l i ≤ a) := by
  have nn (i : ι) : 0 ≤ l i := by
    rw [← diag_entry d,raw_energy]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have tr : ∑ i, l i ≤ 1 := by
    rw [← axis_trace d]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_starProjection_apply_le _ _) _).trans en
  obtain ⟨n,hn⟩ := exists_nat_gt θ⁻¹
  have pay : 1 ≤ (n:ℝ)*θ := by
    rw [← div_le_iff₀ tp,one_div]
    exact hn.le
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp tp pay nn tr
  exact ⟨u,sep,hi,fun i h => (lo i h).trans q⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
