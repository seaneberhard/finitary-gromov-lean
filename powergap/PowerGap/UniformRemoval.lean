/- Growth project. The estimates on the discarded subspaces. Apache-2.0. -/
module
public import PowerGap.UniformProbes

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Identifying a listed covariance with the one-input marginal. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

def singleTail (tag : Ω) (D₀ : Type) : ({i // i ≠ tag} → D₀) ≃ (Vacant {tag} → D₀) where
  toFun g i := g ⟨i.val,by simpa using i.property⟩
  invFun g i := g ⟨i.val,by simpa using i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.reframed (h : Listed tag b₀ u L z) (g : {i // i ≠ tag} → D₀) :
    reframe (Sketch.splitAt tag D₀) b₀ u g = z (L (singleTail tag D₀ g)) := by
  have he (i) : loneChart tag D₀ ((Sketch.splitAt tag D₀).symm (i,g)) =
      (i,singleTail tag D₀ g) := by
    have hd (x) : loneChart tag D₀ x =
        ((Sketch.splitAt tag D₀ x).1,singleTail tag D₀ (Sketch.splitAt tag D₀ x).2) := rfl
    rw [hd,Equiv.apply_symm_apply]
  apply mat_injective
  ext v
  rw [← b₀.sum_repr' v]
  simp only [map_sum,map_smul,reframe,pack_at,h _,he]

def frontSlot (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.support (h : Listed tag b₀ u L z) (hs : ∀ i, u i ∈ P) (j : A₀) :
    z j ∈ frontSlot P E := by
  obtain ⟨g,rfl⟩ := ((singleTail tag D₀).trans L).surjective j
  rw [Equiv.trans_apply,← h.reframed g]
  intro x
  rw [← b₀.sum_repr' x,map_sum]
  refine P.sum_mem fun i _ => ?_
  rw [map_smul,reframe,pack_at]
  exact P.smul_mem _ (hs _)

variable [DecidableEq D₀] {D : Finset (Rot E)}

theorem Listed.fixed (h : Listed tag b₀ u L z) (mov : Steady D b₀ u δ)
    (en : ∑ j, ‖u j‖^2 ≤ 1) :
    Fixed D (fun U => congrIsometry U U) (mat (raw z)) δ := by
  have q := (mov.pairs tag).comm ((reframe_total (Sketch.splitAt tag D₀) b₀ u).le.trans en)
  have hv : raw (reframe (Sketch.splitAt tag D₀) b₀ u) = raw z := by
    unfold raw
    rw [← ((singleTail tag D₀).trans L).sum_comp]
    simp only [Equiv.trans_apply,h.reframed]
  rwa [hv] at q

end

/-! The motion from a spectral cut on one pair of slots. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem comm_complement (Q : Submodule ℝ E) (V : Rot E) :
    commError Qᗮ.starProjection V = commError Q.starProjection V := by
  rw [commError,commError,Q.starProjection_orthogonal',sub_mul,one_mul,mul_sub,mul_one]
  rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
    -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]

variable [DecidableEq D₀] {D : Finset (Rot E)} {H : Submodule ℝ (E ⊗[ℝ] E)}
    {v : (Ω → D₀) → E}

omit [Fintype A₀] in
theorem Listed.trim (h : Listed tag b₀ u L z) (hv : Listed tag b₀ v L (Hᗮ.starProjection ∘ z))
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (fix : Fixed D (fun U => congrIsometry U U) H.starProjection ε) :
    Steady D b₀ v (δ+2*ε) := by
  have r : reframe (Sketch.splitAt tag D₀) b₀ v =
      Hᗮ.starProjection ∘ reframe (Sketch.splitAt tag D₀) b₀ u := by
    funext g
    rw [hv.reframed,Function.comp_apply,Function.comp_apply,h.reframed]
  let c := rowBasis {l // l ≠ tag} D₀
  have p : ‖pack c (reframe (Sketch.splitAt tag D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  intro V hV
  have m : motion b₀ v V ≤ motion b₀ u V + ε := by
    rw [motion_regroup b₀ v V tag c,motion_regroup b₀ u V tag c,slice,r,first_packed,slice]
    refine (front_error _ Hᗮ.starProjection_norm_le _ _ _ _).trans (add_le_add le_rfl ?_)
    rw [comm_complement]
    exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (fix _ hV)
  linarith only [m,mov V hV]

end

/-! Trimming a listed tensor without losing support, motion or the correlation. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {θ γ : ℝ}

theorem Listed.spectral (g : Listed tag b₀ u L z) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1) (flat : SliceFlat z a)
    (tp : 0 < θ) (gp : 0 < γ) (q : θ+(finrank ℝ E:ℝ)^2*γ ≤ a)
    (low : 2*‖raw z‖^2 ≤ θ*(∑ j, ‖z j‖^2)) :
    ∃ (v : (Ω → D₀) → E) (y : A₀ → E ⊗[ℝ] E),
      Listed tag b₀ v L y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (δ+2*((finrank ℝ E:ℝ)^4*(γ⁻¹*δ))) ∧ TripleFlat y a ∧
      ∑ j, ‖z j‖^2 ≤ 2*(∑ j, ⟪z j,y j⟫) := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨s,sep,hi,lo⟩ := cut_position tp gp d e (dim.symm ▸ q :
    θ+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*γ ≤ a)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ z
  let v (j : Ω → D₀) := mat (y (L ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L y := fun _ => rfl
  have ap : 0 ≤ a := le_trans (by positivity) q
  refine ⟨v,y,hv,?_,?_,g.trim hv mov en ?_,
    ⟨flat.trim d b₀ s,ap,axis_frame d lo ap⟩,axis_gain d hi tp low⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => tp.trans (hi _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (z i)) 2).trans e
  intro V hV
  have b := d.cut (X:=op (congrIsometry V V)) sep gp (g.fixed mov en V hV)
  rw [dim,← pow_mul] at b
  exact b

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The Hilbert–Schmidt norm of the weight Gram matrix controls every mixture. -/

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

def GramCost (c : B₀ → A₀ → ℝ) (a : ℝ) : Prop :=
  (∑ i, ∑ k, (∑ j, c j i*c j k)^2) ≤ a^2

omit [FiniteDimensional ℝ E] in
theorem GramCost.vectors {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, c j i • x i) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  let f := fun v : A₀ × A₀ => ∑ j, c j v.1*c j v.2
  let g := fun v : A₀ × A₀ => ⟪x v.1,x v.2⟫
  have v : ∑ j, ‖y j‖^2 = ∑ u, f u*g u := by
    rw [Fintype.sum_prod_type]
    simp only [f,g,sum_mul]
    simp_rw [show ∀ i, (∑ k, ∑ j, c j i*c j k*⟪x i,x k⟫) =
        ∑ j, ∑ k, c j i*c j k*⟪x i,x k⟫ from fun _ => sum_comm]
    rw [sum_comm (f:=fun i j => ∑ k, c j i * c j k * ⟪x i,x k⟫)]
    refine sum_congr rfl fun j _ => ?_
    rw [e,← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [real_inner_comm (x i) (x k)]; ring
  have u : ∑ z, f z^2 ≤ a^2 := by rw [Fintype.sum_prod_type]; exact h
  have w : ∑ z, g z^2 ≤ (∑ i, ‖x i‖^2)^2 := by
    rw [Fintype.sum_prod_type,sq (∑ i, ‖x i‖^2),sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => sq_inner_bound _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [v,mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans (mul_le_mul u w (by positivity) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem GramCost.combine {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Each single-slot marginal gains a square root of the original purity. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem TwoIndex.gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    GramCost (columns o b₀ u) (‖raw (groupedRows (h.source b₀ u))‖) := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ l, columns o b₀ u l r * columns o b₀ u l s := by
    trans ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫
    · simp only [groupedRows, PiLp.inner_apply, TwoIndex.source, pack_inner]
      rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [columns]
    rw [← b₀.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (u ((splitSet o D₀).symm (a,s))) (b₀ k)]
  unfold GramCost
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [he])

theorem TwoIndex.slots_tight (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (‖raw (groupedRows (h.source b₀ u))‖*a) := by
  have v := h.gram b₀ u
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) (norm_nonneg _) ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) (norm_nonneg _))
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) (norm_nonneg _) ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) (norm_nonneg _))
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! Retain cubic mass when an orthogonal projection keeps at least half the energy. -/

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

theorem weighted_pair {x : A₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ → E}
    (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, z j = ∑ i, c j i • x i) :
    (∑ j, ⟪z j,y j⟫)^2 ≤ ‖raw x‖*‖raw y‖ := by
  have eq : ∑ j, ⟪z j,y j⟫ = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact real_inner_le_norm (raw x) (raw y)

theorem Mixing.recover {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (gain : a ≤ 2*(∑ p, ⟪z p,y p⟫)) (pos : 0 < a) :
    a^3 ≤ 16*(Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  have e : ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
    intro j
    ext k
    rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  have eq : (∑ j, ⟪groupedRows z j,groupedRows y j⟫) = ∑ p, ⟪z p,y p⟫ := by
    rw [Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply]
  have w := weighted_pair (y:=groupedRows y) h.weights e
  rw [eq] at w
  have m := (pow_le_pow_left₀ pos.le gain 2)
  rw [mul_pow] at m
  have m' := m.trans (mul_le_mul_of_nonneg_left w (sq_nonneg 2))
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (2^2*(‖raw (groupedRows x)‖*‖raw (groupedRows y)‖))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) m' 2
    _ = 16*(‖raw (groupedRows x)‖^2*‖raw (groupedRows y)‖^2) := by ring
    _ ≤ 16*(a*((Fintype.card C₀:ℝ)*‖raw y‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul balance (trace_loss y) (sq_nonneg _) pos.le) (by norm_num)
    _ = _ := by ring

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A gap for the spectral projection and its motion allowance. -/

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

variable {τ d : ℝ}

theorem mass_margin (dp : 0 < d) (dim : d ≤ τ)
    (q : 1 ≤ b*τ) :
    2*b/d + d^2*(τ^4)⁻¹ ≤ b*(3/d) := by
  have tp := dp.trans_le dim
  have a : d^3 ≤ b*τ^4 := calc
    _ ≤ τ^3 := pow_le_pow_left₀ dp.le dim _
    _ ≤ b*τ*τ^3 := le_mul_of_one_le_left (by positivity) q
    _ = _ := by ring
  have x : d^2*(τ^4)⁻¹ ≤ b/d := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) dp,← pow_succ]
    exact a
  linarith only [x,show 2*b/d+b/d=b*(3/d) by ring]

theorem mass_motion (h : 80000 ≤ τ) (dp : 0 < d) (dim : d ≤ τ) (nn : 0 ≤ δ) :
    40*δ+2*(d^4*(((τ^4)⁻¹)⁻¹*(40*δ))) ≤ τ^20*δ := by
  have tp : 1 ≤ τ := by linarith
  rw [inv_inv]
  refine le_trans (b:=40*δ+2*(τ^4*(τ^4*(40*δ)))) (by gcongr) ?_
  rw [show 40*δ+2*(τ^4*(τ^4*(40*δ))) = (40+80*τ^8)*δ by ring]
  refine mul_le_mul_of_nonneg_right ?_ nn
  have p := one_le_pow₀ tp (n:=8)
  calc
    _ ≤ τ*τ^8 := by nlinarith only [p,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ τ^8)]
    _ ≤ τ^20 := by rw [← pow_succ'];exact pow_le_pow_right₀ tp (by decide)

theorem mass_high (dp : 0 < d) (bp : 0 < b) (eq : b^2 = a) (u : a ≤ 1)
    (low : d*μ ≤ a^2) : 2*μ ≤ 2*b/d*a := by
  have v : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (u.trans_eq (by norm_num))) zero_le_one
  have ab : a ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le v
  have p := (sq_nonneg b).trans_eq eq
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  nlinarith only [low,mul_le_mul_of_nonneg_right ab p]

end

/-! Bound a matrix by applying the squared Gram estimate once more. -/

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

def pairWeight (w : B₀ → A₀ → ℝ) (j k : B₀) := ∑ i, w j i * w k i

def TwiceBound (w : B₀ → A₀ → ℝ) (b : ℝ) : Prop :=
  GramCost (pairWeight w) (b^2)

omit [FiniteDimensional ℝ E] in
theorem frame_pair (w : B₀ → A₀ → ℝ) (x : A₀ → E) (y : B₀ → E) :
    (∑ j, ⟪y j, ∑ i, w j i • x i⟫) =
      ∑ i, ⟪x i, ∑ j, w j i • y j⟫ := by
  simp only [inner_sum, real_inner_smul_right]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_twice (w : B₀ → A₀ → ℝ) (y : B₀ → E) (j : B₀) :
    (∑ i, w j i • ∑ k, w k i • y k) = ∑ k, pairWeight w j k • y k := by
  simp only [pairWeight, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [sum_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_young (b : ℝ) (x y : A₀ → E) :
    2*b*(∑ i, ⟪x i,y i⟫) ≤ b^2*(∑ i, ‖x i‖^2) + ∑ i, ‖y i‖^2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := sq_nonneg ‖b • x i - y i‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.vectors {w : B₀ → A₀ → ℝ} (h : TwiceBound w b)
    (p : 0 < b) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, w j i • x i) :
    ∑ j, ‖y j‖^2 ≤ b*(∑ i, ‖x i‖^2) := by
  let v := fun i => ∑ j, w j i • y j
  let q := fun j => ∑ i, w j i • v i
  have vk : ∑ i, ‖v i‖^2 ≤ b*(∑ j, ‖y j‖^2) := by
    have est := GramCost.vectors (c:=pairWeight w) (a:=b^2) h (sq_nonneg b)
      (x:=y) (y:=q) (frame_twice w y)
    have r : (∑ j, ⟪y j,q j⟫) = ∑ i, ‖v i‖^2 := by
      rw [show (∑ j, ⟪y j,q j⟫) = ∑ i, ⟪v i,v i⟫ from frame_pair w v y]
      simp only [real_inner_self_eq_norm_sq]
    have f := frame_young b y q
    rw [r] at f
    apply le_of_mul_le_mul_left _ p
    nlinarith only [f,est]
  have r : (∑ i, ⟪x i,v i⟫) = ∑ j, ‖y j‖^2 := by
    rw [show (∑ i, ⟪x i,v i⟫) = ∑ j, ⟪y j,∑ i, w j i • x i⟫ from (frame_pair w x y).symm]
    simp only [← e, real_inner_self_eq_norm_sq]
  have f := frame_young b x v
  rw [r] at f
  apply le_of_mul_le_mul_left _ p
  nlinarith only [f,vk]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.combine {c : B₀ → A₀ → ℝ} (h : TwiceBound c a)
    (p : 0 < a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Apply the estimate to the grouped rows of the first contraction. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem twiceBound_of_gram {w : B₀ → A₀ → ℝ} {x : A₀ → E} {y : B₀ → E}
    (h : ∀ i l, ⟪x i,x l⟫ = ∑ k, w k i*w k l)
    (e : ∀ j, y j = ∑ i, w j i • x i) (cost : ‖raw y‖ ≤ b^2) :
    TwiceBound w b := by
  have eq (j s : B₀) : ⟪y j,y s⟫ = ∑ k, pairWeight w k j * pairWeight w k s := by
    rw [e, e]
    simp only [sum_inner, real_inner_smul_left]
    simp only [inner_sum, real_inner_smul_right, h, mul_sum]
    simp_rw [show ∀ i, (∑ l, ∑ k, w j i * (w s l * (w k i * w k l))) =
      ∑ k, ∑ l, w j i * (w s l * (w k i * w k l)) from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [pairWeight,pairWeight,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  unfold TwiceBound GramCost
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) cost 2)
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [eq])

omit [FiniteDimensional ℝ E] in
theorem Mixing.grouped {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) :
    ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
  intro j
  ext k
  rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
  exact h.formula j k

theorem TwoIndex.pair_gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ j, ‖u j‖^2 ≤ 1)
    (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2) :
    TwiceBound (columns o b₀ u) b := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ l, columns o b₀ u l r * columns o b₀ u l s := by
    trans ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫
    · simp only [groupedRows, PiLp.inner_apply, TwoIndex.source, pack_inner]
      rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [columns]
    rw [← b₀.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (u ((splitSet o D₀).symm (a,s))) (b₀ k)]
  exact twiceBound_of_gram he (h.mixing b₀ en).grouped cost

theorem TwoIndex.slots_twice (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bp : 0 < b) (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2)
    (en : ∑ j, ‖u j‖^2 ≤ 1) (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (b*a) := by
  have v := h.pair_gram b₀ en cost
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) bp ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) bp.le)
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) bp ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) bp.le)
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The paired rows record at least the cube of the original purity. -/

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

theorem Mixing.moment {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (en : ∑ i, ‖z i‖^2 = a) (pos : 0 < a) :
    a^3 ≤ ‖raw (groupedRows z)‖^2 := by
  have eq : (∑ j, ⟪groupedRows z j,groupedRows z j⟫) = a := by
    rw [← en,Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply,real_inner_self_eq_norm_sq]
  have w := weighted_pair (y:=groupedRows z) h.weights h.grouped
  rw [eq] at w
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (‖raw (groupedRows x)‖*‖raw (groupedRows z)‖)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) w 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right balance (sq_nonneg _)

theorem trim_lower {r₀ d m l : ℝ} (p : 0 < r₀) (hn : 0 ≤ l)
    (loss : 8*l ≤ r₀*(3-b)) (bp : 0 < b)
    (split : r₀^2 ≤ 2*(d*m) + 2*l^2) : r₀^2 ≤ 16*d*m := by
  have h : 8*l ≤ 3*r₀ := by nlinarith only [loss,mul_pos p bp]
  nlinarith only [split,pow_le_pow_left₀ (by positivity : 0 ≤ 8*l) h 2,sq_nonneg r₀]

end

/-! A separated low spectral subspace with simultaneous energy and marginal bounds. -/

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
    {y : B₀ × C₀ → E} {r₀ d γ : ℝ}

theorem axis_some (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (cost : ‖raw (groupedRows y)‖ = r₀)
    (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d) (rp : 0 < r₀)
    (bp : 0 < b) (eq : b^2 = r₀) (bs : b ≤ 1)
    (gp : 0 < γ) (margin : ∀ w : ℝ, b ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d))
    (small : 16*d*‖raw y‖^2 ≤ r₀) :
    ∃ (w : ℝ) (s : Finset ι), b ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      r₀*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : b ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < r₀*w^2 := by
    have wp := bp.trans_le h
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,hi,lt⟩ := below b le_rfl
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/b) (by norm_num : (1:ℝ) < 2)
  have top := ((div_lt_iff₀ bp).mp h).le
  have lim := dyadic_tail diag bp dp rp small (fun w hw _ => by
    obtain ⟨r,z,m⟩ := below w hw
    exact ⟨r,z,m.le⟩) n le_rfl (by linarith) top s hi
  have p := grouped_trim (axis f s) y
  rw [cost,card] at p
  rw [eq,← sq] at lt
  exact lt.not_ge (trim_lower rp (by positivity) lim bp p)

end

/-! Choose a spectral threshold across all scales down to the square root of the grouped moment. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.band {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : ∀ b : ℝ, 0 < b → ‖raw (groupedRows x)‖ ≤ b^2 →
      SliceFlat x (b*(3/(finrank ℝ E:ℝ))))
    (across : TripleFlat x (3/(finrank ℝ E:ℝ))) (ep : 0 < η)
    (high : η^2 ≤ a)
    (moment : a^3 ≤ ‖raw (groupedRows x)‖^2)
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      a^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  let r₀ := ‖raw (groupedRows x)‖
  let b := √r₀
  have e := g.energy.ge.trans en
  have rp : η^3 ≤ r₀ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) high 3).trans moment
  have rpos := lt_of_lt_of_le (by positivity) rp
  have rs : r₀ ≤ 1 := le_of_sq_le_sq ((grouped_cost x).trans
    (pow_le_pow_left₀ (by positivity) e 2)) zero_le_one
  have eq : b^2 = r₀ := Real.sq_sqrt rpos.le
  have bp : 0 < b := Real.sqrt_pos_of_pos rpos
  have bs : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (rs.trans_eq (by norm_num))) zero_le_one
  rcases le_total r₀ (16*(finrank ℝ E:ℝ)*‖raw x‖^2) with hi|lo
  · have tp : 1 ≤ τ := by linarith
    refine ⟨u,x,1,g,supp,en,mov.relax (mul_le_mul_of_nonneg_right
      ((by linarith : 40 ≤ τ).trans (le_self_pow₀ tp (by decide))) nn),by simpa using across,?_,?_⟩
    · exact moment.trans (((sq r₀).le.trans (mul_le_of_le_one_right rpos.le rs)).trans hi)
    simpa using rp.trans hi
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have margin (w : ℝ) (hw : b ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    have rb : r₀ ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le bs
    exact mass_margin dp dim (q.trans (mul_le_mul_of_nonneg_right
      (rp.trans (rb.trans hw)) (dp.le.trans dim)))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := axis_some d e (r₀:=r₀) rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) rpos bp eq bs (by positivity) margin lo
  have wp := bp.trans_le hw
  have kw : r₀ ≤ w^2 := eq.ge.trans (pow_le_pow_left₀ bp.le hw _)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨(flat w wp kw).trim d b₀ s,ap,axis_frame d lo₀ ap⟩,?_,?_⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  · intro V hV
    have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
    rw [dim₀,← pow_mul] at t₀
    exact t₀
  · exact moment.trans ((sq r₀).le.trans ((mul_le_mul_of_nonneg_left kw rpos.le).trans pay))
  exact (mul_le_mul_of_nonneg_right rp (sq_nonneg w)).trans pay

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Recover both the motion bound and the improved marginal bound from the same contraction. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem TwoIndex.band (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (ep : 0 < η) (high : η^2 ≤ purity (splitSet o D₀) u)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Twin o → D₀) → E) (y : ((↥o → D₀) × D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed (leading i) b₀ v (h.rest D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      (purity (splitSet o D₀) u)^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have mix := h.mixing b₀ en
  have l := h.listed b₀ u
  have a := twin_norm b₀ o u (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o u f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ u).trans (pow_le_one₀ (by positivity) en))
  have p : 0 < purity (splitSet o D₀) u := lt_of_lt_of_le (by positivity) high
  refine l.band (twin_support support b₀ o) ((move.twin en o).relax (by linarith)) m
    (fun _ bp cost => h.slots_twice b₀ bp cost en flat)
    (mix.slots (by positivity) flat across) ep high
    (mix.moment (h.retained b₀ u).le (l.energy.symm.trans a) p) big dp dim q nn

end

/-! Allow the two rescaling bounds to use different powers. -/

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

theorem mass_pay_weak {w d m : ℝ} {i j k : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i ≤ a) (nn : 0 ≤ w) (dn : 0 ≤ d) (mn : 0 ≤ m)
    (cost : a^j*w ≤ 16*d*m) (room : i*j < k) :
    w ≤ d*power t k*m := by
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (invPower_pos big i).le high j) nn).trans cost
  rw [invPower_pow,invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  calc
    _ ≤ power t (i*j)*(16*d*m) := v
    _ = d*(16*power t (i*j))*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dn) mn

theorem mass_normalize_band {d m c : ℝ} {i j k h : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (cost : a^3 ≤ 16*d*m) (light : (invPower t h)^3*c^2 ≤ 16*d*m)
    (r : i*3 < k) (s : h*3 < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t k ∧ (e*c)^2 ≤ d*power t j := by
  have p := mass_pay_weak big high.le zero_le_one dp.le mn (by rwa [mul_one]) r
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big k)) p
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mass_pay_weak big le_rfl (sq_nonneg c) dp.le mn light s)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A product formula for two Gram matrices of slices. -/

section
open Sketch

variable {U V : Type} [Fintype U] [Fintype V]

def sliceGram (x : U → V → ℝ) (r s : U) : ℝ := ∑ k, x r k * x s k

theorem slice_product (x y : U → V → ℝ) :
    ∑ r, ∑ s, sliceGram x r s * sliceGram y r s =
      ∑ k, ∑ l, (∑ r, x r k * y r l)^2 := by
  rw [← Fintype.sum_prod_type' (fun r s => sliceGram x r s * sliceGram y r s),
    ← Fintype.sum_prod_type' (fun k l => (∑ r, x r k * y r l)^2)]
  unfold sliceGram
  simp only [sq, sum_mul_sum]
  have u (r s : U) : ∑ k, ∑ l, x r k*x s k*(y r l*y s l) =
      ∑ q : V × V, x r q.1*x s q.1*(y r q.2*y s q.2) := by rw [Fintype.sum_prod_type]
  simp_rw [u]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem square_exchange {ι : Type} (S : Finset ι) (g : ι → U → U → ℝ) :
    ∑ i, ∑ j, (∑ e ∈ S, g e i j)^2 = ∑ e ∈ S, ∑ f ∈ S, ∑ i, ∑ j, g e i j*g f i j := by
  rw [← Fintype.sum_prod_type' (fun i j => (∑ e ∈ S, g e i j)^2)]
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The third marginal controls the product of two Gram matrices. -/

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

variable {x : A₀ × C₀ → E} {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem Across.column_bound (h : Across x a) (ap : 0 ≤ a) (b : A₀ → ℝ) :
    FrameBound (fun k => ∑ i, b i • x (i,k)) ((∑ i, b i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • ∑ i, b i • x (i,k) = ∑ i, b i • ∑ k, f k • x (i,k) := by
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector b (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (h f) (by positivity))


def sliceCoords (x : A₀ × C₀ → E) (v : E) (r : A₀) (k : C₀) : ℝ := ⟪x (r,k),v⟫

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.product_le (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    l u * a := by
  rw [slice_product,← diag_entry diag,raw_energy,Fintype.sum_prod_type,sum_comm (f:=fun r k => ⟪x (r,k),f u⟫^2),sum_mul]
  refine sum_le_sum fun k _ => ?_
  have b := h.column_bound ap (fun i => ⟪x (i,k), f u⟫) (f v)
  simp only [sum_inner,real_inner_smul_left, f.orthonormal.norm_eq_one, one_pow, mul_one] at b
  exact b

theorem Across.both_products (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    min (l u) (l v) * a := by
  rcases le_total (l u) (l v) with uv|vu
  · rw [min_eq_left uv]; exact h.product_le ap diag u v
  rw [min_eq_right vu]
  refine le_trans (le_of_eq ?_) (h.product_le ap diag v u)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Resolving the Gram matrix into orthogonal slices. -/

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

variable {x : A₀ × C₀ → E} {ι : Type} [Fintype ι]

theorem projected_pair (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (v w : E) :
    ⟪(axis f s).starProjection v,(axis f s).starProjection w⟫ =
    ∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
  have p := axis_energy f s (v+w)
  rw [map_add,norm_add_sq_real,axis_energy,axis_energy] at p
  have h : ∑ i ∈ s, ⟪v+w,f i⟫^2 =
      (∑ i ∈ s, ⟪v,f i⟫^2) + (∑ i ∈ s, ⟪w,f i⟫^2) + 2*∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_add_left]
    ring
  linarith only [p,h]

omit [Fintype A₀] in
theorem projected_gram (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (x : A₀ × C₀ → E) (r q : A₀) :
    ⟪groupedRows ((axis f s).starProjection ∘ x) q, groupedRows ((axis f s).starProjection ∘ x) r⟫ =
    ∑ i ∈ s, sliceGram (sliceCoords x (f i)) r q := by
  rw [real_inner_comm]
  simp only [groupedRows,PiLp.inner_apply,Function.comp_apply,projected_pair]
  rw [sum_comm]
  rfl

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.trimmed_sum (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (s : Finset ι) :
    ‖raw (groupedRows ((axis f s).starProjection ∘ x))‖^2 ≤
      (∑ i ∈ s, ∑ j ∈ s, min (l i) (l j))*a := by
  rw [raw_gram]
  simp_rw [projected_gram]
  rw [square_exchange s (fun i => sliceGram (sliceCoords x (f i))),sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => h.both_products ap diag i j

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A bound on the cumulative mass from the second moment at every threshold. -/

section
open Sketch

variable {ι : Type} {s : Finset ι} {l : ι → ℝ} {z t : ℝ}

theorem cumulative_tail (zp : 0 ≤ z) (tp : 0 ≤ t)
    (pos : ∀ i ∈ s, 0 < l i) (cap : ∀ i ∈ s, l i ≤ t)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, l i ≤ 4*z*t := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]; positivity
    obtain ⟨j,hj,h⟩ := s.exists_max_image l ne
    have jp := pos j hj
    let r := s.filter fun i => l i ≤ l j/2
    have small : r ⊂ s := by
      refine ⟨filter_subset _ _,fun hs => ?_⟩
      have a := (mem_filter.mp (hs hj)).2
      linarith
    have low := ih r small (by positivity : 0 ≤ l j/2)
      (fun i hi => pos i (small.1 hi)) (fun _ h => (mem_filter.mp h).2)
      (fun _ g => part _ (Subset.trans g small.1))
    have high : ∑ i ∈ s \ r, l i ≤ 2*z*l j := by
      apply le_of_mul_le_mul_left _ jp
      rw [mul_sum]
      have q := part (s \ r) sdiff_subset _ jp (fun i hi => h i (sdiff_subset hi))
      refine le_trans ?_ (show 2*(∑ i ∈ s \ r, l i^2) ≤ l j*(2*z*l j) by linarith)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have p := sdiff_subset hi
      have v : l j/2 ≤ l i := le_of_not_ge fun g => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨p,g⟩)
      nlinarith only [mul_le_mul_of_nonneg_right v (pos i p).le]
    rw [← sum_sdiff small.1]
    linarith only [low,high,mul_le_mul_of_nonneg_left (cap j hj) zp]

theorem tail_min (zp : 0 ≤ z)
    (pos : ∀ i ∈ s, 0 < l i) (en : ∑ i ∈ s, l i ≤ 1)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, ∑ j ∈ s, min (l i) (l j) ≤ 8*z := by
  classical
  let w (i j : ι) := if l j ≤ l i then l j else 0
  have f : ∑ i ∈ s, ∑ j ∈ s, w i j ≤ 4*z := by
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 4*z) en)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [w,← sum_filter]
    exact cumulative_tail zp (pos i hi).le (fun _ h => pos _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => part _ (Subset.trans h (filter_subset _ _)))
  refine le_trans (b:=∑ i ∈ s, ∑ j ∈ s, (w i j+w j i)) ?_ ?_
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    dsimp [w]
    split_ifs <;> have a := min_le_left (l i) (l j) <;> have b := min_le_right (l i) (l j) <;>
      linarith [pos i hi,pos j hj]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => w j i)]
  linarith

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The weighted estimate for the discarded directions avoids logarithmic loss. -/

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
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem low_squares (diag : Diagonal f (mat (raw y)) l)
    {r s : Finset ι} (hp : ∀ i ∈ r, 0 < l i) (low : ∀ i ∈ r, i ∉ s) :
    ∑ i ∈ r, l i ^2 ≤ ‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  rw [pair_norm f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r) (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (hp i hi).le (low_diagonal diag (low i hi)) 2

theorem weighted_small (diag : Diagonal f (mat (raw y)) l)
    (dp : 0 < d) {s : Finset ι} (hi : ∀ i ∈ s, 2/d < l i)
    (bad : ∀ w : ℝ, 1 ≤ w → ∃ r : Finset ι,
      (∀ i ∈ r, 2*w/d < l i) ∧ 16*d*‖raw ((axis f r)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2)
    {u : Finset ι} (us : u ⊆ s) {b : ℝ} (bp : 0 < b) (cap : ∀ i ∈ u, l i ≤ b)
    (rp : 0 ≤ ρ) :
    ∑ i ∈ u, l i^2 ≤ (ρ*d/64)*b^2 := by
  rcases u.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  obtain ⟨j,hj⟩ := ne
  have q := ((div_lt_iff₀ dp).mp (hi j (us hj))).trans_le (mul_le_mul_of_nonneg_right (cap j hj) dp.le)
  obtain ⟨r,hr,m⟩ := bad (b*d/2) (by linarith)
  have v := low_squares (r:=u) (s:=r) diag
    (fun i h => lt_trans (by positivity) (hi i (us h))) (fun i h h' => by
      have e := (div_lt_iff₀ dp).mp (hr i h')
      linarith only [e, mul_le_mul_of_nonneg_right (cap i h) dp.le])
  refine v.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  linarith only [m]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A spectral cut with a linear bound on the reciprocal purity. -/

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
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem split_projected (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (y : B₀ × C₀ → E) :
    ‖raw (groupedRows y)‖^2 ≤
      2*((Fintype.card C₀:ℝ)*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2) +
      2*‖raw (groupedRows ((axis f s).starProjection ∘ y))‖^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (trace_loss ((axis f s)ᗮ.starProjection ∘ y)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  simp only [raw_gram, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [grouped_split (axis f s) y]
  exact (show ∀ r v : ℝ, (r+v)^2 ≤ 2*r^2 + 2*v^2 from
    fun r v => by nlinarith only [sq_nonneg (r-v)]) _ _

theorem pick_weighted (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (ac : Across y (3/d))
    (cost : ‖raw (groupedRows y)‖^2 = ρ) (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d)
    (gp : 0 < γ) (margin : ∀ w : ℝ, 1 ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d)) :
    ∃ (w : ℝ) (s : Finset ι), 1 ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      ρ*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : 1 ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2 := by
    have wp : 0 < w := by linarith
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,h,price⟩ := below 1 le_rfl
  rw [mul_one] at h
  rw [one_pow,mul_one] at price
  have rp : 0 ≤ ρ := by rw [← cost]; positivity
  have z : 0 ≤ ρ*d/64 := by positivity
  have tr : ∑ i ∈ s, l i ≤ 1 := by
    rw [← axis_trace diag]
    exact le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((axis f s).norm_starProjection_apply_le (y i)) 2) en
  have tail := tail_min z (fun i hi => lt_trans (by positivity) (h i hi)) tr
    (fun _ us _ bp cap => weighted_small diag dp h below us bp cap rp)
  have hi := (ac.trimmed_sum (by positivity) diag s).trans
    (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [show 8*(ρ*d/64)*(3/d)=3*ρ/8 by field_simp;ring] at hi
  have p := split_projected f s y
  rw [card,cost] at p
  linarith only [rp,hi,price,p]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A direct covariance cut with loss linear in the reciprocal purity. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.direct {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : SliceFlat x (3/(finrank ℝ E:ℝ)))
    (ac : Across x (3/(finrank ℝ E:ℝ)))
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ ‖raw (groupedRows x)‖^2*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have tp : 0 < τ := dp.trans_le dim
  have margin (w : ℝ) (hw : 1 ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    exact mass_margin dp dim (one_le_mul_of_one_le_of_one_le hw (by linarith))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := pick_weighted d e ac rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) (by positivity) margin
  have wp : 0 < w := by linarith
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  have big : 3/(finrank ℝ E:ℝ) ≤ w*(3/(finrank ℝ E:ℝ)) := le_mul_of_one_le_left (by positivity) hw
  have a : SliceFlat x (w*(3/(finrank ℝ E:ℝ))) :=
    ⟨fun t => (flat.left t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _)),
      fun t => (flat.right t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _))⟩
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨a.trim d b₀ s,ap,axis_frame d lo₀ ap⟩,hw,pay⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  intro V hV
  have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
  rw [dim₀,← pow_mul] at t₀
  exact t₀

def TwoIndex.original (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {i.val} → D₀) ≃ (Vacant o → D₀) × D₀ :=
  (singleTail i.val D₀).symm.trans (h.tail D₀)

omit [Fintype Ω] [DecidableEq D₀] in
theorem TwoIndex.original_listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed i.val b₀ u (h.original D₀) (h.source b₀ u) := by
  intro v
  change u v = mat (h.source b₀ u (h.tail D₀ (Sketch.splitAt i.val D₀ v).2)) (b₀ (Sketch.splitAt i.val D₀ v).1)
  rw [h.single,reframe,pack_at,Prod.mk.eta,Equiv.symm_apply_apply]

theorem TwoIndex.direct (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (Vacant o → D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed i.val b₀ v (h.original D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ purity (splitSet o D₀) u*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have v := (h.original_listed b₀ u).direct support (move.relax (by linarith : 20*δ ≤ 40*δ))
    en flat across big dp dim nn
  rw [h.retained] at v
  exact v

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Bounding both rescaling factors directly. -/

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

theorem direct_normalization {d m c : ℝ} {i j : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (one : 1 ≤ c) (cost : a*c^2 ≤ 16*d*m)
    (room : i < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t j ∧ (e*c)^2 ≤ d*power t j := by
  have v := (mul_le_mul_of_nonneg_right high.le (sq_nonneg c)).trans cost
  rw [invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  have q : c^2 ≤ d*power t j*m := calc
    _ ≤ power t i*(16*d*m) := v
    _ = d*(16*power t i)*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dp.le) mn
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big j))
    ((one_le_pow₀ one (n:=2)).trans q)
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]


end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The sharper bound pays for the next cutoff. -/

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

theorem square_cut {d : ℕ} (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < d)
    (m : a^2 ≤ (d:ℝ)*power t (indexDim-440000*Θ.v+8000*Θ.u+1)) :
    a^2*(3/(d:ℝ))^2 ≤ invPower t (indexDim-220000*Θ.v+4500*Θ.u) := by
  have b : 6000001 ≤ t := by omega
  have e : power t (indexDim-160*Θ.u) ≤ (d:ℝ) := Nat.cast_le.mpr high.le
  have p := (power_pos b _).trans_le e
  refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
  rw [show (d:ℝ)*power t (indexDim-440000*Θ.v+8000*Θ.u+1)*(3/(d:ℝ))^2 = 9*power t (indexDim-440000*Θ.v+8000*Θ.u+1)*(d:ℝ)⁻¹ by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (power_pos b _) e)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (power_pos b _).le)).trans
    (power_inv_gain b (by have := Θ.shape;omega) (by norm_num))

end

/-! On the normalized contraction only the loss from geometric thresholds enters the frame estimate. -/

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


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

theorem normalized_square {c : ℝ} {d : ℕ} (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < d)
    (h : TripleFlat z (c*(3/(d:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀))
    (m : (a*c)^2 ≤ (d:ℝ)*power t (indexDim-440000*Θ.v+8000*Θ.u+1)) (en : a^2 * ∑ x, ‖u x‖^2 = 1) :
    power t (indexDim-220000*Θ.v+4000*Θ.u) * ‖mat (raw (fun x => a • u x))‖ ≤ 1/8 ∧
    ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) (fun x => a • u x) ≤ invPower t (indexDim-220000*Θ.v+3992*Θ.u-1) := by
  have e : a^2*(c*(3/(d:ℝ)))^2 ≤ invPower t (indexDim-220000*Θ.v+4500*Θ.u) := by
    convert square_cut big high m using 1
    ring
  obtain ⟨l,q⟩ := normalization_margin big
  refine ⟨?_,?_⟩
  · have f := ((h.first_bound w eq).scale a).op (by positivity)
    exact (mul_le_mul_of_nonneg_left (f.trans e) (power_pos (by omega) _).le).trans l
  intro o ho
  rw [scale_purity]
  refine (mul_le_mul_of_nonneg_left (h.cuts w eq o ho) (sq_nonneg _)).trans ?_
  rw [show (a^2)^2*((c*(3/(d:ℝ)))^2*∑ x, ‖u x‖^2) =
      a^2*(c*(3/(d:ℝ)))^2 * (a^2*∑ x, ‖u x‖^2) by ring,en,mul_one]
  exact e.trans q

end

/-! The scale bound also suffices for the motion. -/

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

theorem normal_square {d : ℕ} (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : (d:ℝ) ≤ testScale t)
    (p : 0 ≤ ε) (m : a^2 ≤ (d:ℝ)*power t (indexDim-440000*Θ.v+8000*Θ.u+1)) :
    a*(testScale t^30*ε) ≤ testScale t^60*ε := by
  have b : 6000001 ≤ t := by omega
  have f : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  have l := (pair_room big wide).2
  have vp := (pair_room big wide).1
  have x : power t (indexDim-440000*Θ.v+8000*Θ.u+1) ≤ testScale t :=
    (power_mono b (by have := Θ.shape;omega : (indexDim-440000*Θ.v+8000*Θ.u+1) ≤ (indexDim:ℕ))).trans
      (l.1.trans ((le_self_pow₀ (by linarith : 1 ≤ pairScale t)
        (by decide : (11:ℕ) ≠ 0)).trans l.2))
  have w : a ≤ testScale t := le_of_sq_le_sq (m.trans
    ((mul_le_mul dim x (power_pos b _).le (by linarith)).trans_eq (sq _).symm)) (by linarith)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ ap (by decide)))

end

/-! Use the covariance of the original slices. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem Selected.no_square_fourth {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+37 ≤ t)
    (h : TripleFlat y (c*(3/(finrank ℝ E:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ j, x j = doubleRow b₀ y (j i₀) (j j₀) (j k₀))
    (support : ∀ j, x j ∈ Pᗮ)
    (high : invPower t (indexDim-440000*Θ.v+8000*Θ.u) < ρ)
    (one : 1 ≤ c) (cost : ρ*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^30 * tightTime t k η i)) : False := by
  have big := z.big
  have fp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos (by omega) (indexDim-160*Θ.u)).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨a,ap,j,m,m₁⟩ := direct_normalization (j:=(indexDim-440000*Θ.v+8000*Θ.u+1)) (by omega) high fp
    (sq_nonneg _) one cost (by have := Θ.shape;omega)
  rw [← w.energy eq] at j
  obtain ⟨fl,cuts⟩ := normalized_square z.big z.high h w eq m₁ j
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have v := (move.scale ap.le).relax (normal_square big z.wide z.test_room.2.1 tp m)
  refine d.forbid_cuts z cap stop d.same ((scale_energy a x).trans j)
    (fun i => Pᗮ.smul_mem _ (support i)) v ?_ fl cuts
  rw [w.card]
  exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by have := Θ.shape;omega) t)

end

/-! A listed tensor can now be tested using the mass and scaled covariance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

theorem Selected.no_square_listed {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+37 ≤ t)
    (h : TripleFlat z₁ (c*(3/(finrank ℝ E:ℝ)))) (eq : Listed tag b₀ x L₀ z₁)
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t (indexDim-440000*Θ.v+8000*Θ.u) < ρ)
    (one : 1 ≤ c) (cost : ρ*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^20 * tightTime t k η i)) : False := by
  refine d.no_square_fourth z cap stop h (lone_three tag) eq.twin
    (twin_support support b₀ {tag}) high one cost ?_
  refine (move.twin en {tag}).relax ?_
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have a := z.test_room.1
  have q : 2 ≤ testScale t := by linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tp
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

end

/-! The screened contractions obey the claimed purity cutoff. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}


variable {i₀ j₀ : ↥o}

theorem Selected.no_square_triple (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+37 ≤ t)
    (h : TwoIndex i₀ j₀)
    (flat : SliceFlat (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t (indexDim-440000*Θ.v+8000*Θ.u) < purity (splitSet o D₀) x)
    (move : Steady (relatives u B) b₀ x (20 * tightTime t k η i)) : False := by
  have big := z.big
  have large : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos large (indexDim-160*Θ.u)).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  obtain ⟨v,y,c,l,r,e,m,f,w,a⟩ := h.direct flat across support en move
    z.test_room.1 dp z.test_room.2.1 tp
  exact d.no_square_listed z cap stop f l r e high w a m

end

/-! All three input estimates needed for the large covariance follow from the one-slot estimate. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [Nonempty D₀] in
theorem Selected.projected_slices (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    {i₀ j₀ : ↥o} (h : TwoIndex i₀ j₀) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)))
      (3/(finrank ℝ E:ℝ)) := by
  have a := (reframe_total (Sketch.splitAt i₀.val D₀) b₀ x).le.trans en
  exact h.project al (d.moving_slots z stop ext a (move.pairs i₀.val))

theorem Selected.screened_bound (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (size : o.card = 2)
    (moving : Steady (relatives u B) b₀ (screened z₀ o (Cᗮ.starProjection ∘ x))
      (20 * tightTime t k η i)) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t (indexDim-440000*Θ.v+8000*Θ.u) := by
  obtain ⟨i₀,j₀,h⟩ := choose_pair size
  have step₀ : k+1 ≤ t := by omega
  by_contra! high
  exact d.no_square_triple z le_rfl stop h (d.projected_slices z step₀ ext al en move h)
    (h.across (d.projected_slices z step₀ ext al en move h.swap))
    (fun j => orthogonal_le ext.le (Cᗮ.smul_mem _ (proj_mem Cᗮ (x j))))
    ((masked_energy C o z₀ x).trans en) high moving

end

/-! No spread, supported, steady tensor of low order can be harmonic in every output-input pair. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable [Finite I]

theorem Selected.no_harmonic (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (spread : Spread (t^(indexDim-360*Θ.u)) (mat (raw x))) : False := by
  obtain ⟨o,size,high⟩ := d.steady_triple z stop ext al en support harm move ord spread
  obtain ⟨p₀,a₀,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have m := move.twice en al fix size (a₀.trans r₀) tp
  exact high.not_ge (d.screened_bound z stop ext al en move size m)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A small projection between two subspaces gives a controlled decomposition in their sum. -/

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

variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}

def Angled (P Q : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, ‖Q.starProjection x‖ ≤ (1/4)*‖x‖

theorem Angled.divide (a : Angled P Q) (h : w ∈ P ⊔ Q) :
    ∃ x ∈ P, ∃ y ∈ Q, x+y = w ∧ ‖x‖ ≤ 3*‖w‖ ∧ ‖y‖ ≤ 2*‖w‖ := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
  have f := Q.norm_starProjection_apply_le (x+y)
  rw [map_add,starProjection_eq_self_iff.mpr hy] at f
  have g := norm_sub_le (Q.starProjection x + y) (Q.starProjection x)
  rw [add_sub_cancel_left] at g
  have k := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at k
  refine ⟨x,hx,y,hy,rfl,?_⟩
  constructor <;> linarith only [g,f,k,a x hx,norm_nonneg (x+y)]

theorem proj_inner_bound (G : Submodule ℝ E) (x y : E) (hy : y ∈ G) :
    ⟪x,y⟫ ≤ ‖G.starProjection x‖*‖y‖ := by
  have g := G.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at g
  rw [sub_eq_zero.mp g]
  exact real_inner_le_norm _ _

theorem Angled.total (a : Angled P Q) (x : E) :
    ‖(P ⊔ Q).starProjection x‖ ≤ 3*‖P.starProjection x‖+2*‖Q.starProjection x‖ := by
  let V := P ⊔ Q
  let w := V.starProjection x
  have m : w ∈ V := proj_mem _ _
  rcases eq_or_ne ‖w‖ 0 with z|z
  · change ‖w‖ ≤ _
    rw [z]
    positivity
  obtain ⟨y,hy,u,hu,e,l,r⟩ := a.divide m
  have id : ⟪x,w⟫ = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (by rw [← inner_sub_left];exact V.starProjection_inner_eq_zero x w m)
  have p := mul_le_mul_of_nonneg_left l (norm_nonneg (P.starProjection x))
  have q := mul_le_mul_of_nonneg_left r (norm_nonneg (Q.starProjection x))
  have f := add_le_add ((proj_inner_bound P x y hy).trans p) ((proj_inner_bound Q x u hu).trans q)
  rw [← inner_add_right,e,id] at f
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm z))
  change ‖w‖*‖w‖ ≤ _
  linarith only [f]

end

/-! The subspace satisfying both constraints moves by at most four commutator errors. -/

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

variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}

variable (c₀ : ∀ x, P.starProjection (R₀ x) = R₀ (P.starProjection x))
  (d : ∀ x, ‖Q.starProjection (R₀ x)-R₀ (Q.starProjection x)‖ ≤ ε*‖x‖)

include c₀ d in
theorem Angled.outer (a : Angled P Q) (h : x ∈ (P ⊔ Q)ᗮ) :
    ‖(P ⊔ Q).starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  have p : P.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_left h)
  have q : Q.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_right h)
  have f := d x
  rw [q,map_zero,sub_zero] at f
  refine (a.total _).trans ?_
  rw [c₀,p,map_zero,norm_zero,mul_zero,zero_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left f (by norm_num)

include c₀ d in
theorem Angled.inner (a : Angled P Q) (ep : 0 ≤ ε) (h : x ∈ P ⊔ Q) :
    ‖(P ⊔ Q)ᗮ.starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨y,hy,u,hu,e,_,r⟩ := a.divide h
  have p : R₀ y ∈ P ⊔ Q := (show P ≤ P ⊔ Q from le_sup_left)
    (starProjection_eq_self_iff.mp (by rw [c₀,starProjection_eq_self_iff.mpr hy]))
  have q : Q.starProjection (R₀ u) ∈ P ⊔ Q :=
    (show Q ≤ P ⊔ Q from le_sup_right) (proj_mem _ _)
  have f := d u
  rw [starProjection_eq_self_iff.mpr hu,norm_sub_rev] at f
  conv_lhs => rw [← e]
  rw [map_add,map_add,starProjection_orthogonal_apply_eq_zero p,zero_add]
  have l := (P ⊔ Q)ᗮ.norm_starProjection_apply_le (R₀ u-Q.starProjection (R₀ u))
  rw [map_sub,starProjection_orthogonal_apply_eq_zero q,sub_zero] at l
  exact l.trans (f.trans ((mul_le_mul_of_nonneg_left r ep).trans_eq (by ring)))

include c₀ d in
theorem Angled.motion (a : Angled P Q) (ep : 0 ≤ ε) (x : E) :
    ‖(P ⊔ Q)ᗮ.starProjection x - R₀ ((P ⊔ Q)ᗮ.starProjection x)‖ ≤
      ‖x - R₀ x‖ + 4*ε*‖x‖ := by
  let V := P ⊔ Q
  let y := Vᗮ.starProjection x
  let w := V.starProjection x
  have eq : R₀ x = R₀ y + R₀ w := by
    rw [← map_add]
    simp only [y,w,starProjection_orthogonal_val,sub_add_cancel]
  have r := (a.outer c₀ d (proj_mem Vᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le _) (by positivity))
  have l := (a.inner c₀ d ep (proj_mem V x)).trans
    (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _) (by positivity))
  have w₀ : y - R₀ y =
      Vᗮ.starProjection (x-R₀ x)+Vᗮ.starProjection (R₀ w)-V.starProjection (R₀ y) := by
    rw [eq,map_sub,map_add,starProjection_orthogonal_val (R₀ y)]
    change y - R₀ y = y - _ + _ - _
    abel
  change ‖y - R₀ y‖ ≤ _
  rw [w₀]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (Vᗮ.norm_starProjection_apply_le _) l)) r).trans_eq ?_)
  ring

end

/-! The range of a projection on the first slot, and its movement under tensor rotation. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

def firstSpace (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

theorem first_space_apply (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    (firstSpace P F).starProjection X = firstOp P.starProjection X := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · intro y
    rw [first_apply]
    exact proj_mem _ _
  intro W h
  have c : firstOp P.starProjection W = W := by
    apply mat_injective
    ext y
    rw [first_apply,starProjection_eq_self_iff.mpr (h y)]
  rw [inner_sub_left,first_move,c,sub_self]

theorem first_space_orth (h : T₀ ∈ (firstSpace P F)ᗮ) (v : F) : mat T₀ v ∈ Pᗮ := by
  rw [← starProjection_apply_eq_zero_iff,first_space_apply] at h
  rw [← starProjection_apply_eq_zero_iff,← first_apply,h,map_zero,zero_apply]

theorem first_space_equiv (h : commError P.starProjection R₀ ≤ ε)
    (S₀ : Rot F) (X : E ⊗[ℝ] F) :
    ‖(firstSpace P F).starProjection (congrIsometry R₀ S₀ X) -
        congrIsometry R₀ S₀ ((firstSpace P F).starProjection X)‖ ≤ ε*‖X‖ := by
  rw [first_space_apply,first_space_apply,first_interchange]
  refine (first_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end

/-! Project to the intersection of the two kernels. The norm and the movement costs are uniform. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

def jointPart (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :=
  (L ⊔ firstSpace P F)ᗮ.starProjection X

theorem joint_left (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    jointPart L P X ∈ Lᗮ :=
  orthogonal_le le_sup_left (proj_mem _ _)

theorem joint_right (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E)
    (X : E ⊗[ℝ] F) (v : F) : mat (jointPart L P X) v ∈ Pᗮ :=
  first_space_orth (orthogonal_le le_sup_right (proj_mem _ _)) v

theorem joint_norm (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    ‖jointPart L P X‖ ≤ ‖X‖ := norm_starProjection_apply_le _ _

theorem joint_close (g : Angled L₀ (firstSpace P F)) (X : E ⊗[ℝ] F) :
    ‖X-jointPart L₀ P X‖ ≤ 3*‖L₀.starProjection X‖ + 2*‖firstOp P.starProjection X‖ := by
  rw [jointPart,starProjection_orthogonal_val,sub_sub_cancel,← first_space_apply]
  exact g.total X

theorem joint_move (g : Angled L₀ (firstSpace P F))
    (c : ∀ x, L₀.starProjection (congrIsometry R₀ S₀ x) =
      congrIsometry R₀ S₀ (L₀.starProjection x))
    (d : commError P.starProjection R₀ ≤ ε) (X : E ⊗[ℝ] F) (en : ‖X‖ ≤ 1) :
    ‖jointPart L₀ P X - congrIsometry R₀ S₀ (jointPart L₀ P X)‖ ≤
      ‖X - congrIsometry R₀ S₀ X‖ + 4*ε := by
  have ep := (commError_nonneg _ _).trans d
  exact (g.motion c (first_space_equiv d S₀) ep X).trans
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) en))

end

/-! Uniform space for pair insertions and first-slot projections over the full range of orders. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

theorem FieldData.rank_ratio (z : FieldData t p s B J K η) (rank : finrank ℝ P ≤ t^(indexDim-360*Θ.u)) :
    1000000 * (finrank ℝ P:ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 1000000*finrank ℝ P ≤ finrank ℝ E :=
    (Nat.mul_le_mul (by omega : 1000000 ≤ t) rank).trans ((pow_succ' _ _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega)).trans z.high.le))
  exact_mod_cast a

omit [DecidableEq Ω] in
theorem FieldData.insertion_cost (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) :
    2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    1000000 * (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 6000001 ≤ t := by omega
  have units : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have n : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4 * power t (99000*Θ.v) := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul units (Nat.cast_le.mpr ord) (Nat.cast_nonneg _) (by norm_num)
  have m := (power_gain a (by have := Θ.shape;omega : (99000*Θ.v) < (99000*Θ.v+1))
    (by norm_num : (4000000:ℝ) ≤ 6000001))
  have bound : 1000000*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t (99000*Θ.v+1) := by
    linarith only [m,n]
  have lower : power t (indexDim-160*Θ.u) ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  refine ⟨Real.le_sqrt_of_sq_le ?_,bound.trans ((power_mono a (by have := Θ.shape;omega)).trans lower)⟩
  have s₀ : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t (99000*Θ.v+1) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans bound
  refine (pow_le_pow_left₀ (by positivity) s₀ 2).trans ?_
  rw [sq,power_mul]
  exact (power_mono a (by have := Θ.shape;omega)).trans lower

end

/-! On the insertion subspace the first-slot restriction has very small norm. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_cap (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) (rank : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (h : T₀ ∈ inserts b₀ c₀ J K) :
    ‖firstOp P.starProjection T₀‖ ≤ (1/64)*‖T₀‖ := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨b,x⟩ := z.insertion_cost ord
  have w := insertion_rank b₀ c₀ z.units d b P T₀ h
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  refine w.trans ?_
  have l : (4*(finrank ℝ P:ℝ)+Fintype.card (Ω × UnitIndex J K))*2 ≤
      (finrank ℝ E:ℝ)*(1/64:ℝ)^2 := by linarith only [x,a,dp]
  rw [mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_angle (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) (rank : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Angled (inserts b₀ c₀ J K) (firstSpace P F) := by
  intro T h
  rw [first_space_apply]
  exact (z.insertion_cap ord rank h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem FieldData.projection_cap (z : FieldData t p s B J K η)
    (rank : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) :
    ‖firstOp P.starProjection T₀‖ ≤ 1/64 := by
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt z.high)
  rw [marginal_norm] at flat
  apply le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) (first_rank P T₀) 2).trans ?_)
    (by norm_num)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_left _ dp
  linarith only [a,dp,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ P))]

end

/-! Read an abstract tensor in any fixed orthonormal coordinates of the tail. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

def readRows (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F)
    (l : Ω → D₀) := mat X (c₀ l)

omit [DecidableEq D₀] [Nonempty D₀]
    [DecidableEq (Rot E)] in
theorem read_energy (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) : ∑ l, ‖readRows c₀ X l‖^2 = ‖X‖^2 := (pair_norm c₀ X).symm

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem read_cov (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) :
    mat (raw (readRows c₀ X)) = marginal X := by
  rw [← pack_cov c₀]
  exact congrArg marginal (rebuild c₀ X)

omit [Nonempty D₀] in
theorem read_steady (move : InPlace b₀ c₀ u B T₀ ε) :
    Steady (relatives u B) b₀ (readRows c₀ T₀) (2*ε) := by
  intro V hv
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (move V hv)) (by norm_num)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have r : pack c₀ (readRows c₀ T₀) = T₀ := rebuild c₀ T₀
  unfold motion
  rw [displacement,← displacement b₀ c₀,r]

end

/-! A residual of norm at least two thirds remains spread after a small correction. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem spread_after (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (mass : 2/3 ≤ ‖T₀‖) (flat : (r:ℝ)*‖marginal T₀‖ ≤ 1/8)
    (err : ‖T₀-Y₀‖ ≤ 1/8) :
    Spread r (mat (raw (readRows c₀ Y₀))) := by
  let x := readRows c₀ T₀
  let y := readRows c₀ Y₀
  have a : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8 := by unfold x; rwa [read_cov]
  have e : ∑ l, ‖x l-y l‖^2 ≤ 1/64 := by
    have f := pow_le_pow_left₀ (norm_nonneg _) err 2
    rw [pair_norm c₀] at f
    simp only [map_sub,sub_apply] at f
    exact f.trans (by norm_num)
  have m : 4/9 ≤ ∑ l, ‖x l‖^2 := by
    rw [show x = readRows c₀ T₀ from rfl,read_energy]
    exact (by norm_num : (4:ℝ)/9 ≤ (2/3:ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) mass _)
  intro f v h
  have l := (trace_little f v x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans a)
  have b := raw_total x f
  rw [← sum_add_sum_compl v] at b
  change 1/8 ≤ ∑ l ∈ vᶜ, ⟪mat (raw y) (f l),f l⟫
  linarith only [l,b,m,e,trace_shift f vᶜ x y]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The projection to harmonic tensors supported off the selected space preserves spread and near invariance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Selected.stable_inserts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (b₀ : OrthonormalBasis D₀ ℝ E)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    BlockStable b₀ c₀ u B (inserts b₀ c₀ J K) :=
  inserts_stable b₀ c₀ (fun _ h => z.left _ (d.sub.1 h)) (fun _ h => z.right _ (d.sub.1 h))

omit [Nonempty D₀] in
theorem Selected.joint_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v))
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      Spread (t^(indexDim-360*Θ.u)) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e

end

/-! Low-order tensors with small insertion defect and a flat first marginal have norm below two thirds. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

theorem Selected.joint_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (fee : 4*ε ≤ pairScale t * rankTime t k η i) :
    2*(ε+4*rankTime t k η i) ≤ pairScale t*rankTime t k η i := by
  have p := (d.time_cost z stop).1
  linarith only [fee,p,mul_le_mul_of_nonneg_right (pair_room z.big z.wide).1 p]

variable [Finite I]

theorem Selected.low_residual (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (en : ‖T₀‖ ≤ 1) (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε)
    (fee : 4*ε ≤ pairScale t*rankTime t k η i) :
    ‖T₀‖ ≤ 2/3 := by
  by_contra! h
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by have := Θ.shape;omega : (100*Θ.u:ℕ) ≤ (99000*Θ.v)))
  obtain ⟨x,l,s,f,m,g⟩ := d.joint_tensor z o h.le en flat defect move
  exact d.no_harmonic z stop ext fix al l s f
    (m.relax (d.joint_price z (by omega) fee)) ord g

end

/-! A projection bound on insertions controls the insertion defect after a cut of a harmonic tensor. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

theorem slot_defect (h : ∀ X ∈ L₀, ‖firstOp P.starProjection X‖ ≤ (1/64)*‖X‖)
    (harm : T₀ ∈ L₀ᗮ) (en : ‖T₀‖ ≤ 1) :
    ‖L₀.starProjection (firstOp Pᗮ.starProjection T₀)‖ ≤ 1/64 := by
  let X := firstOp Pᗮ.starProjection T₀
  let H := L₀.starProjection X
  have m : H ∈ L₀ := proj_mem _ _
  have e : ⟪X,H⟫ = ‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have w := L₀.starProjection_inner_eq_zero X H m
    rw [inner_sub_left] at w
    exact sub_eq_zero.mp w
  have z : ⟪T₀,H⟫ = 0 := (mem_orthogonal' _ _).mp harm H m
  have f : ‖H‖^2 = ⟪T₀,-firstOp P.starProjection H⟫ := by
    rw [← e,show X = firstOp Pᗮ.starProjection T₀ from rfl,first_orth,inner_sub_left,z,first_move,inner_neg_right,zero_sub]
  have l := (real_inner_le_norm T₀ (-firstOp P.starProjection H)).trans
    (mul_le_of_le_one_left (norm_nonneg _) en)
  rw [norm_neg,← f] at l
  change ‖H‖ ≤ 1/64
  rcases (norm_nonneg H).eq_or_lt with q|q
  · rw [← q];norm_num
  exact le_of_mul_le_mul_right (by rw [← sq];exact l.trans (h H m)) q

end

/-! Polynomial costs of one covariance cut fit inside the factor at index five. -/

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

theorem poly_under {n k j : ℕ} (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : (n:ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have v : n ≤ (2:ℕ)^(t^j) := by
    refine bound.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le k).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ l).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast v

omit Θ in
theorem cut_factor {n : ℕ} (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : n ≤ t^indexDim) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have g : 6000001 ≤ t := by omega
  have d : (n:ℝ) ≤ B := poly_under big dim
    ((by omega : indexDim ≤ t).trans (Nat.le_self_pow (by decide) t)) (by decide)
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big g 4 (by decide))
  have k := pow_le_pow_left₀ (Nat.cast_nonneg _) d 4
  refine le_trans ?_ (tower_raise g (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem cut_flat [FiniteDimensional ℝ F] {d : ℕ} (X : E ⊗[ℝ] F) (a : √(d:ℝ)*‖mat X‖ ≤ 3/2) :
    (d:ℝ)*‖marginal X‖ ≤ 100 := by
  have u := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← marginal_norm] at u
  exact u.trans (by norm_num)

end

/-! One extraction and a contracting remainder. The same lemma will serve at small and large orders. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

def ResidualBound (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (μ : ℝ) :=
  ∀ T, ‖T‖ ≤ 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 100 →
    ‖L.starProjection T‖ ≤ 1/64 → InPlace b₀ c₀ u B T μ → ‖T‖ ≤ 2/3

def Removal (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (C : Submodule ℝ E)
    (t : ℕ) (μ δ : ℝ) :=
  ∀ ⦃T ε⦄, ‖T‖ ≤ 1 → InPlace b₀ c₀ u B T ε → 0 ≤ ε → tower t 5*ε ≤ μ →
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b₀ c₀ u B H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b₀ c₀ u B W (tower t 5*ε/4) ∧
      ‖firstOp Cᗮ.starProjection (T-H-W)‖ ≤ δ

omit [Nonempty D₀] in
theorem FieldData.one_removal {μ ρ : ℝ} (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))))
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v))
    (st : BlockStable b₀ c₀ u B (inserts b₀ c₀ J K))
    (res : ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) μ)
    (cap : Captures (relatives u B) id (t^(indexDim-360*Θ.u)) ρ δ C)
    (dp : 0 ≤ δ) (pay : μ ≤ ρ) (room : ρ ≤ η*tower t (220000*Θ.v-1340*Θ.u)) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t μ δ := by
  intro T ε en fix ep cost
  let L := inserts b₀ c₀ J K
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans en
  have zf : InPlace b₀ c₀ u B Z ε := (st.orth b₀ c₀).project b₀ c₀ fix
  have sm := mul_le_mul_of_nonneg_right (cut_factor z.big z.wide z.dim) ep
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ ρ := by
    refine le_trans ?_ (cost.trans pay)
    linarith only [sm,ep,mul_nonneg (pow_nonneg (Nat.cast_nonneg (finrank ℝ E)) 4) ep]
  have rp := z.room.2.2.1
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b₀ c₀)
    zn (z.rigid _ keep) ((Nat.zero_le _).trans_lt z.high) (by omega) zf (ok.trans room)
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b₀ c₀ u B W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have o : ‖L.starProjection W‖ ≤ 1/64 :=
    slot_defect (fun _ h => z.insertion_cap ord rank.le h) (proj_mem Lᗮ T) zn
  have wn : ‖W‖ ≤ 2/3 := res W ((first_contract _ _).trans zn)
    (cut_flat W flat) o (fun V hV => (w V hV).trans (by
      linarith only [cost,mul_nonneg (tower_pos t 5).le ep]))
  refine ⟨L.starProjection T,W,proj_mem L T,(L.norm_starProjection_apply_le T).trans en,
    st.project b₀ c₀ fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := (starProjection_orthogonal_val _).symm
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  exact (first_capture cap rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end

/-! Iterate the extraction with an abstract price and tolerance, following PowerGap.ManyRemovals. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Removal.repeat {μ : ℝ} {T : E ⊗[ℝ] F}
    (step : Removal b₀ c₀ u B L₀ Q t μ δ)
    (big : 6000001 ≤ t) (dp : 0 ≤ δ)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b₀ c₀ u B T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ μ) :
    ∃ H ∈ L₀, ‖H‖ ≤ 3 ∧ InPlace b₀ c₀ u B H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*δ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L₀.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) dp))
  | succ q ih =>
    let B₁ := tower t 5
    have bigB : 3 ≤ B₁ := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B₁ := tower_one _ _
    have pos : 0 < B₁ := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B₁*ε ≤ B₁^q*(B₁*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := step
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b₀ c₀ u B ((3/2:ℝ) • W) (B₁*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b₀ c₀ V W‖ ≤ B₁*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L₀.add_mem h (L₀.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B₁^q*(B₁*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

end

/-! The selected projection can be used for all the bounded-order removal steps. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

theorem Selected.capture_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    pairScale t*rankTime t k η i /4 ≤ rankStep t*rankTime t k η i ∧
    rankStep t*rankTime t k η i ≤ η*tower t (220000*Θ.v-1340*Θ.u) := by
  have m := z.big
  obtain ⟨l,_,e,g⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have x : pairScale t ≤ rankStep t :=
    tower_mono (by omega) (by decide)
  have a := (pair_room z.big z.wide).1
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right x l,mul_le_mul_of_nonneg_right a l,l],
    (wide_budget z.big l).1.trans (e.trans g)⟩

variable [Finite I]

theorem Selected.low_removal (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t
      (pairScale t*rankTime t k η i/4) (localError t) := by
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by have := Θ.shape;omega : (100*Θ.u:ℕ) ≤ (99000*Θ.v)))
  have pay := d.capture_price z (by omega)
  intro T ε en mov ep cost
  refine z.one_removal (d.keep z.room.1 le_rfl d.same) o (d.stable_inserts z b₀ c₀) ?_
    ext.cap (by unfold localError rankStep;have := tower_pos t 100000;positivity) pay.1 pay.2 en mov ep cost
  intro X n f a m
  exact d.low_residual z stop ext fix al ord n f a m (by linarith)

end

/-! Explicit geometric iteration lengths for a small reduced covariance. -/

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

theorem repeat_price {j : ℕ} (big : 120000000 ≤ t) :
    (tower t 5)^(2*t^j) ≤ tower t (j+6) := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  have a : 5+j+1 = j+6 := by omega
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (5+j)).symm.le.trans (by rw [a])))

theorem repeat_decay (t j : ℕ) : (2/3:ℝ)^(2*t^j) ≤ (tower t j)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem repeat_fit (big : 120000000 ≤ t) (p : 0 ≤ ε) :
    (tower t 5)^(2*t^10)*(tower t 20*ε) ≤ pairScale t * ε/4 := by
  have a : 6000001 ≤ t := by omega
  have r := (repeat_price (j:=10) big).trans (tower_mono a (by decide : 10+6 ≤ 20))
  have q := tower_pos t 20
  have w : 4 ≤ tower t 20 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ p
  refine le_trans ?_ (tower_raise a (by decide : 20 < 100) (by omega : 3 ≤ t))
  rw [pow_succ (tower t 20) 2,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right r q.le) w (by norm_num) (by positivity)

theorem repeat_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ 3*localError t+(2/3:ℝ)^(2*t^10) ≤ 2*(tower t 10)⁻¹ := by
  have a : 6000001 ≤ t := by omega
  have p := tower_pos t 10
  have m : 18*tower t 10 ≤ rankStep t := by
    refine le_trans ?_ (tower_raise a (by decide : 10 < 100000) (by omega : 2 ≤ t))
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (18:ℝ) ≤ 80000).trans (tower_big a _ (by decide))) p.le
  have q := (by positivity : 0 < 18*tower t 10).trans_le m
  have r := one_div_le_one_div_of_le (by positivity : 0 < 18*tower t 10) m
  rw [one_div,one_div,mul_inv] at r
  unfold localError
  exact ⟨by positivity,by linarith only [repeat_decay t 10,r]⟩

end

/-! A bounded-order tensor is approximated after projection by an element of the insertion subspace. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I]

theorem Selected.low_fit (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (en : ‖T₀‖ ≤ 1)
    (move : InPlace b₀ c₀ u B T₀ (tower t 20 * rankTime t k η i)) :
    ∃ H ∈ inserts b₀ c₀ J K, ‖firstOp Cᗮ.starProjection (T₀-H)‖^2 ≤ (tower t 10)⁻¹ := by
  have h := d.low_removal z stop ext fix al ord c₀
  have e := (d.time_cost z (by omega)).1
  have g := z.big
  have a : 6000001 ≤ t := by omega
  obtain ⟨p,q⟩ := repeat_small z.big
  obtain ⟨H,hH,_,_,w⟩ := h.repeat a p en move (mul_nonneg (tower_pos _ _).le e) _
    (repeat_fit z.big e)
  refine ⟨H,hH,(pow_le_pow_left₀ (norm_nonneg _) (w.trans q) 2).trans ?_⟩
  have m : 4 ≤ tower t 10 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  have y := tower_pos t 10
  rw [mul_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) y]
  nlinarith only [mul_le_mul_of_nonneg_right m y.le]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Apply the existing insertion test to the projection captured by the selected window. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I]

theorem Selected.masked_bound (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^(100*Θ.u)) (j : Ω)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : F) (en : ‖X‖ ≤ 1)
    (move : ∀ V ∈ relatives u B, ‖X - liftRot b₀ c₀ V X‖ ≤ tower t 20 * rankTime t k η i) :
    energy (shadow z₀ (fun x => ⟪X,c₀ x⟫)) ≤
      8*links b₀ J K j (shadow z₀ (fun x => ⟪X,c₀ x⟫))+(tower t 10)⁻¹ := by
  let c := tails j D₀
  have m : InPlace b₀ c u B (focusAt b₀ c₀ j X) (tower t 20 * rankTime t k η i) := by
    intro V hv
    unfold c
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact move V hv
  have n : ‖focusAt b₀ c₀ j X‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have o := (Fintype.card_subtype_le (fun a : Ω => a ≠ j)).trans ord
  obtain ⟨Y,g,e⟩ := d.low_fit z stop ext fix al o n m
  obtain ⟨sm,a⟩ := z.insertion_cost (o.trans
    (Nat.pow_le_pow_right z.room.1 (by have := Θ.shape;omega : (100*Θ.u:ℕ) ≤ (99000*Θ.v))))
  have al' : Aligned b₀ z₀ (forbidden J K C) := by rwa [ext.field]
  have r : 8*(4*(finrank ℝ (forbidden J K C):ℝ) +
      Fintype.card ({l // l ≠ j} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ) := by
    rw [ext.field]
    linarith only [a,z.rank_ratio ext.rank,Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)]
  have v := (masked_estimate z.units al' ((Nat.zero_le _).trans_lt z.high) sm r
    (focusAt b₀ c₀ j X) Y g).trans (add_le_add le_rfl e)
  rwa [show entries b₀ j (focusAt b₀ c₀ j X) = fun l => ⟪X,c₀ l⟫ from
    funext (entries_focus b₀ c₀ j X)] at v

end

/-! All reduced covariances through order sixteen pass the existing contraction tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

theorem Selected.small_tests (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    {X : (Ω → D₀) → ℝ} (norm : energy X ≤ 1)
    (mov : ∀ V ∈ relatives u B, 4*energy (fun x => X x - turn b₀ V X x) ≤
      (tower t 20 * rankTime t k η i)^2) :
    Tested b₀ J K z₀ 16 (tower t 10)⁻¹ X := by
  intro S g j
  let c := EuclideanSpace.basisFun (S ⊕ S → D₀) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(100*Θ.u) := by
    have t₀ := z.big
    rw [Fintype.card_sum,Fintype.card_coe]
    exact (by omega : S.card + S.card ≤ t).trans (Nat.le_self_pow (by have := Θ.shape;omega) _)
  have a : ‖vector c (reduced S X)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives u B) :
      ‖vector c (reduced S X)-liftRot b₀ c V (vector c (reduced S X))‖ ≤
        tower t 20 * rankTime t k η i := by
    apply le_of_sq_le_sq _ (mul_nonneg (tower_pos _ _).le (d.time_cost z (by omega)).1)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (mov V v)
  have e := d.masked_bound z stop ext fix al size (.inl j) c _ a w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end

/-! All reduced covariances up to the growing cutoff pass the existing contraction tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

theorem Selected.many_tests (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    {X : (Ω → D₀) → ℝ} (norm : energy X ≤ 1)
    (mov : ∀ V ∈ relatives u B, 4*energy (fun x => X x - turn b₀ V X x) ≤
      (tower t 20 * rankTime t k η i)^2) :
    Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ X := by
  intro S g j
  let c := EuclideanSpace.basisFun (S ⊕ S → D₀) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(100*Θ.u) := by
    have t₀ := z.big
    rw [Fintype.card_sum,Fintype.card_coe]
    have g₁ : S.card + S.card ≤ t * t^4 := by
      rw [← two_mul]
      exact Nat.mul_le_mul (by omega) g
    rw [← pow_succ'] at g₁
    exact g₁.trans (Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega))
  have a : ‖vector c (reduced S X)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives u B) :
      ‖vector c (reduced S X)-liftRot b₀ c V (vector c (reduced S X))‖ ≤
        tower t 20 * rankTime t k η i := by
    apply le_of_sq_le_sq _ (mul_nonneg (tower_pos _ _).le (d.time_cost z (by omega)).1)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (mov V v)
  have e := d.masked_bound z stop ext fix al size (.inl j) c _ a w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end

/-! Two nested orthogonal projections have a common eigenbasis. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem eigen_nest (h : P ≤ C) {y : E}
    (e : P.starProjection y + C.starProjection y = η • y) :
    (P.starProjection y = 0 ∨ y ∈ P) ∧ (C.starProjection y = 0 ∨ y ∈ C) := by
  have a := congrArg P.starProjection e
  rw [map_add,proj_nested h,proj_nested le_rfl,map_smul,← two_smul ℝ] at a
  have g : η = 2 ∨ P.starProjection y = 0 := by
    have m : (η-2) • P.starProjection y = 0 := by rw [sub_smul,a,sub_self]
    exact (smul_eq_zero.mp m).imp sub_eq_zero.mp id
  have b (k : η ≠ 0) : y ∈ C := by
    have v : η • y ∈ C := e ▸ C.add_mem (h (proj_mem P y)) (proj_mem C y)
    simpa only [inv_smul_smul₀ k] using C.smul_mem η⁻¹ v
  rcases g with g|g
  · subst η
    have l := b (by norm_num)
    rw [starProjection_eq_self_iff.mpr l,two_smul] at e
    exact ⟨.inr (starProjection_eq_self_iff.mp (add_right_cancel e)),.inr l⟩
  refine ⟨.inl g,?_⟩
  by_cases m : η = 0
  · rw [m,zero_smul,g,zero_add] at e
    exact .inl e
  exact .inr (b m)

end

/-! Choosing a common orthonormal basis on the old and the enlarged exceptional spaces. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem aligned_index (b : OrthonormalBasis D₀ ℝ E)
    (h : ∀ j, Pᗮ.starProjection (b j) = 0 ∨ b j ∈ Pᗮ) :
    ∃ q, Aligned b q P := by
  classical
  refine ⟨univ.filter (fun j => b j ∈ Pᗮ),fun j => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next g => rw [one_smul,starProjection_eq_self_iff.mpr g]
  next g => rw [zero_smul,(h j).resolve_right g]

theorem align_two (h : P ≤ C) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q w : Finset (Fin (finrank ℝ E))),
      Aligned b q C ∧ Aligned b w P := by
  let A := Cᗮ.starProjection + Pᗮ.starProjection
  have g : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪Cᗮ.starProjection x + Pᗮ.starProjection x,y⟫ =
      ⟪x,Cᗮ.starProjection y + Pᗮ.starProjection y⟫
    rw [inner_add_left,inner_add_right]
    exact congrArg₂ (·+·) (Cᗮ.starProjection_isSymmetric x y) (Pᗮ.starProjection_isSymmetric x y)
  obtain ⟨b,a,e⟩ := exists_diagonal g
  have f (j) := eigen_nest (orthogonal_le h) (y := b j) (η := a j) (e.eval j)
  obtain ⟨q,hq⟩ := aligned_index b (fun j => (f j).1)
  obtain ⟨w,hw⟩ := aligned_index b (fun j => (f j).2)
  exact ⟨b,q,w,hq,hw⟩

theorem aligned_extra_count (a : Aligned b₀ z₀ C) (b : Aligned b₀ z₁ P) :
    (z₀ᶜ ∩ z₁).card ≤ finrank ℝ (extra P C) := by
  rw [← axis_rank b₀]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,h⟩ := mem_inter.mp x.prop
  exact ⟨b.left _ h,a.right _ (mem_compl.mp g)⟩

end

/-! The trace of a supported tensor sees only the newly added directions. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

omit [Fintype Ω] in
theorem smaller_trace (s : ScalarList J K) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ) (z₀ : Finset D₀)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped z₀ᶜ (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  by_cases m : a ∈ z₁
  · by_cases n : c ∈ z₁
    · simp [clipped,gate,m,n]
    simp [clipped,block_entry s g v m n]
  have e : scalars b₀ x (Function.update (Function.update y none a) j c) = 0 := by
    rw [scalars,Function.update_of_ne (Ne.symm hj),Function.update_self]
    exact (mem_orthogonal' _ _).mp (support _) _ (g.right _ m)
  rw [e,mul_zero,mul_zero]

end

/-! The harmonic term in the weighted recursion costs only the added rank. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem supported_fee [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (a : Aligned b₀ z₀ (forbidden J K C)) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) :
    Fee b₀ J K z₀ (scalars b₀ x) none
      (4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_
  intro j hj B v
  rw [cancel_blocks s a v none j _ (harm j hj v),cut_neg,smaller_trace s g support z₀ v hj]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A uniform bound for the marked terms. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z q : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem uniform_weight {r : ℝ}
    (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r)
    (p : 0 ≤ β) (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight (2*β) (omitOne i (incident b J K q T i)) ≤ 2*β*(r*1) := by
  have part : ∀ B, up (owed b J K q T i) B ≤ (r/256)*CutGram.dust 0 B := by
    intro B
    refine (fee B).trans (le_mul_of_one_le_right (by positivity) ?_)
    simp only [CutGram.dust,pow_zero,inv_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  have v := weight_le (by positivity : 0 ≤ 2*β) part
  rw [weight_mul,weight_dust,pow_zero,inv_one,mul_one] at v
  rw [← down_owed,down_weight]
  refine mul_le_mul_of_nonneg_left (v.trans ?_) (by positivity)
  have e := absorb_exp p 1 (by simpa using budget : (Fintype.card I:ℝ)*β ≤ ((1:ℕ):ℝ))
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ r/256)).trans (by linarith)

theorem uniform_marked_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r : ℝ} (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r) (p : 0 ≤ β)
    (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*(1:ℝ))) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*CutGram.weight β (mark i (values q T))) +
        2*CutGram.weight (2*β) (surplus (values q T))) + CutGram.weight β (CutGram.dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    (uniform_weight fee rp p budget)
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)
end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Closing the weighted sum with an estimate uniform over all sets. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem close_uniform [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K z H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    {r : ℝ} (fee : ∀ B, up (owed b J K z T i) B ≤ (4*((r+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2)/256)
    (budget : (Fintype.card I:ℝ)*β ≤ 1)
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) r η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * CutGram.weight β (surplus (mark i (values z T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨_,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := uniform_marked_sum s pos g norm err fee (by positivity) p budget
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos z T)))) w (by norm_num : (1:ℝ) ≤ 3)
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v
end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Estimate the sum after projecting the output in the smaller tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {q : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem transfer_fee {W : (I → D) → ℝ} [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (CutGram.compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (CutGram.compress (clipped w (colours b J K v)) i j W)) :
    ∀ B, up (owed b J K q T i) B ≤ (4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2)*pureCut q B W := by
  intro B
  by_cases h : i ∈ B
  · have z : up (owed b J K q T i) B = 0 :=
      sum_eq_zero fun j _ => by rw [owed,ite_eq_left (mem_insert_of_mem h)]
    rw [z]
    exact mul_nonneg (by positivity) (cut_nonneg _ _ _)
  let a : Vacant B := ⟨i,h⟩
  have v (k : UnitIndex J K) :
      ∑ j ∈ univ.erase a,
        pureCut q B (CutGram.compress (clipped q (colours b J K k)) i j.val T) ≤
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
    apply le_trans _ (vacant_frame q B W a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))
end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The exceptional part of the output is the only contribution. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}


omit [Fintype Ω] in
theorem keep_marked (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j
        (scalars b₀ ((extra P C).starProjection ∘ x)) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases e : k ∈ z₀ᶜ ∩ z₁
  · have f : b₀ k ∈ extra P C := ⟨g.left _ (mem_inter.mp e).2,
      a.right _ (mem_compl.mp (mem_inter.mp e).1)⟩
    simp only [scalars, Function.update_of_ne (Ne.symm hj), Function.update_self,
      Function.comp_apply,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr f]
  simp [clipped,gate,e]

theorem output_charge [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) (B : Finset (Option Ω)) :
    up (owed b₀ J K z₀ (scalars b₀ x) none) B ≤
      4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2 *
        (∑ j, ‖(extra P C).starProjection (x j)‖^2)^2 := by
  let W := scalars b₀ ((extra P C).starProjection ∘ x)
  rw [add_mul]
  have p := cut_energy z₀ B W
  dsimp only [W] at p
  rw [scalar_energy] at p
  refine le_trans (transfer_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_ B)
    (mul_le_mul_of_nonneg_left p (by positivity))
  intro j hj B v
  rw [cancel_blocks s (show Aligned b₀ z₀ (forbidden J K C) by rwa [cc]) v none j _ (harm j hj v),cut_neg,
    smaller_trace s (show Aligned b₀ z₁ (forbidden J K P) by rwa [pc]) (by rwa [pc]) z₀ v hj,
    keep_marked a g v hj]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! An output energy bound surviving the joint orthogonal projection. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] [DecidableEq (Rot E)] [DecidableEq D₀] in
theorem joint_flat (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (a : Angled (inserts b₀ c₀ J K) (firstSpace P F))
    (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) (C : Submodule ℝ E) :
    (finrank ℝ E:ℝ) *
      ∑ u, ‖(extra P C).starProjection (readRows c₀ (jointPart (inserts b₀ c₀ J K) P T₀) u)‖^2 ≤
    400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω) := by
  let L := inserts b₀ c₀ J K
  let G := L ⊔ firstSpace P F
  let H := extra P C
  obtain ⟨v,hv,w,hw,e,h,_⟩ := a.divide (proj_mem G T₀)
  have ew : firstOp H.starProjection w = 0 := by
    apply mat_injective
    ext u
    rw [first_apply,map_zero,zero_apply]
    exact (starProjection_apply_eq_zero_iff _).mpr
      ((orthogonal_le (show H ≤ Pᗮ from inf_le_left)) (by simpa using (hw u : mat w u ∈ P)))
  have ey : firstOp H.starProjection (jointPart L P T₀) =
      firstOp H.starProjection T₀ - firstOp H.starProjection v := by
    rw [jointPart,starProjection_orthogonal_val,← e,← first_space_apply,map_sub,map_add,
      first_space_apply,first_space_apply,first_space_apply,ew,add_zero]
  have ea : (finrank ℝ E:ℝ)*‖firstOp H.starProjection T₀‖^2 ≤ 100*(finrank ℝ H:ℝ) := by
    rw [marginal_norm] at flat
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (first_rank H T₀) 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ H))]
  have vb : ‖v‖ ≤ 3 := by
    have f := (G.norm_starProjection_apply_le T₀).trans en
    exact h.trans (by linarith only [f])
  have ev : (finrank ℝ E:ℝ)*‖firstOp H.starProjection v‖^2 ≤
      72*((finrank ℝ H:ℝ)+Fintype.card Ω) := by
    refine (insertion_rank b₀ c₀ jk pos small H v hv).trans ?_
    have s : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4*(Fintype.card Ω:ℝ) := by
      rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (small_colours J K) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) vb 2) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity)).trans ?_
    linarith only [s]
  change (finrank ℝ E:ℝ)*_ ≤ 400*((finrank ℝ H:ℝ)+Fintype.card Ω)
  have er : ∑ u, ‖H.starProjection (readRows c₀ (jointPart L P T₀) u)‖^2 =
      ‖firstOp H.starProjection T₀ - firstOp H.starProjection v‖^2 := by
    rw [← ey,pair_norm c₀]
    exact sum_congr rfl fun i _ => by rw [first_apply]; rfl
  refine (congrArg ((finrank ℝ E:ℝ) * ·) er).le.trans ?_
  have nr := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (firstOp H.starProjection T₀) (firstOp H.starProjection v)) 2
  have b := sq_nonneg (‖firstOp H.starProjection T₀‖-‖firstOp H.starProjection v‖)
  have p := Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)
  linarith only [ea, ev, mul_le_mul_of_nonneg_left nr p, mul_nonneg p b,
    Nat.cast_nonneg (α:=ℝ) (finrank ℝ H), Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The extra gain from the energy of the projected tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}


theorem smaller_cost {d r c j R e : ℝ} (dp : 0 < d) (cn : 0 ≤ c) (jn : 0 ≤ j)
    (en : 0 ≤ e) (cr : c ≤ r) (jr : j ≤ r) (flat : d*e ≤ 400*(r+j))
    (room : 25600*r^2 ≤ d*R) :
    4*((c+j)*d⁻¹)^2*e^2 ≤ (4*((R+j)*d⁻¹)^2)/256 := by
  have rp := jn.trans jr
  have a : 16*((c+j)*e) ≤ R+j := by
    apply le_of_mul_le_mul_left _ dp
    have h := mul_le_mul_of_nonneg_left flat (add_nonneg cn jn)
    have w := mul_le_mul (add_le_add cr jr) (add_le_add le_rfl jr)
      (add_nonneg rp jn) (add_nonneg rp rp)
    linarith only [h,w,room,mul_nonneg dp.le jn]
  have b := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right a
    (by positivity : 0 ≤ d⁻¹)) 2
  linarith only [b]

theorem rank_room {d r b t : ℕ} (big : 6000001 ≤ t) (dim : power t b ≤ (d:ℝ))
    (room : r+r < b+(220000*Θ.v-3000*Θ.u)) :
    25600*(power t r)^2 ≤ (d:ℝ)*power t (220000*Θ.v-3000*Θ.u) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right dim (power_pos big _).le)
  rw [sq,power_mul,power_mul]
  exact power_gain big room (by norm_num)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The tensor used in the high-order estimate, with an extra bound. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Selected.flat_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v))
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      (∀ C : Submodule ℝ E, (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
        400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω)) ∧
      Spread (t^(indexDim-360*Θ.u)) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  · exact joint_flat z.units ((Nat.zero_le _).trans_lt z.high) (z.insertion_cost ord).1 a en flat
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e
end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The weighted recursion with the strengthened harmonic inequality supplied separately. Adapted from CutGram.close. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem close_with_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K z H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    {r : ℝ} (fee : Fee b J K z T i (4*((r+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2))
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) r η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * CutGram.weight β (surplus (mark i (values z T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨x,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := marked_sum s pos g norm err fee p
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos z T)))) w x
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v

end

/-! Tail of the weighted recurrence at cutoff t⁴. Adapted from CutGram.tier_tail. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

omit Θ in
theorem dim_ceiling (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    (d:ℝ) ≤ tower t 3 :=
  poly_under big dim ((by omega : indexDim ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)

theorem growing_tail [Fintype I] (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ 1) :
    (d:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) (t^4)) ≤ invPower t 1500 := by
  have h : 6000001 ≤ t := by omega
  rw [invPower,weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos h _),one_mul]
  have f := absorb_exp p (t^3) (cost.trans (power_one h 3))
  have e : power t 1500 ≤ tower t 3 :=
    dim_ceiling big wide (Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega))
  have w := dim_ceiling big wide dim
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos h _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t 3 * (tower t 3)^8 * tower t 3 ≤ tower t 4
  rw [← pow_succ',← pow_succ]
  exact tower_raise h (by decide) (by omega)

omit Θ in
theorem growing_dust (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    2*(tower t 10)⁻¹ ≤ ((2:ℝ)^(t^4))⁻¹ ∧ (d:ℝ)*(2*(tower t 10)⁻¹) ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have m : 2 ≤ tower t 4 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big h _ (by decide))
  have a : 2*(tower t 10)⁻¹ ≤ (tower t 4)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))
  have w := (dim_ceiling big wide dim).trans (tower_mono h (by decide : 3 ≤ 4))
  exact ⟨a,(mul_le_mul w a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩

end

/-! Bounding the terms in the weighted recursion by powers of the parameter. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_price (big : 120000000 ≤ t)
    (dim : t^(indexDim-160*Θ.u) ≤ d) (ord : j ≤ t^(99000*Θ.v+1)) (rank : r ≤ t^(220000*Θ.v-3000*Θ.u))
    (p : 0 ≤ β) (b : β ≤ invPower t (100000*Θ.v)) :
    Ledger (t^4) β d j r (invPower t 1500) ∧ (j:ℝ)*β ≤ 1 ∧ j ≤ d := by
  have h : 6000001 ≤ t := by omega
  have u : 0 < t := by omega
  have e : (d:ℝ)⁻¹ ≤ invPower t (indexDim-160*Θ.u) :=
    inv_anti₀ (power_pos h _) (Nat.cast_le.mpr dim)
  have c : (j:ℝ) ≤ power t (99000*Θ.v+1) := Nat.cast_le.mpr ord
  have g : (r:ℝ)+j ≤ power t (220000*Θ.v-3000*Θ.u+1) := by
    have x : (r:ℝ) ≤ power t (220000*Θ.v-3000*Θ.u) := Nat.cast_le.mpr rank
    have y := c.trans (power_mono h (by have := Θ.shape;omega : (99000*Θ.v+1) ≤ (220000*Θ.v-3000*Θ.u)))
    linarith only [x,y,power_gain h (by have := Θ.shape;omega : (220000*Θ.v-3000*Θ.u) < (220000*Θ.v-3000*Θ.u+1))
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have l : (j:ℝ)*β ≤ 1 :=
    (mul_le_mul c b p (power_pos h _).le).trans
      ((power_inv_bound h (by have := Θ.shape;omega : (99000*Θ.v+1)+1500 ≤ (100000*Θ.v))).trans (invPower_one h _))
  have dp : 0 < d := (pow_pos u _).trans_le dim
  refine ⟨⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),p,by exact_mod_cast dp,
    Nat.cast_nonneg _, (invPower_tiny h (by have := Θ.shape;omega)).trans (by norm_num),?_,?_,?_⟩,l,
      ord.trans ((Nat.pow_le_pow_right u (by have := Θ.shape;omega)).trans dim)⟩
  · refine (mul_le_mul c (pow_le_pow_left₀ p b 2) (sq_nonneg _) (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by have := Θ.shape;omega)
  · exact (mul_le_mul l e (by positivity) zero_le_one).trans
      (by rw [one_mul]; exact invPower_mono h (by have := Θ.shape;omega))
  · have y := pow_le_pow_left₀ (by positivity) g 2
    refine (mul_le_mul (mul_le_mul b y (sq_nonneg _) (invPower_pos h _).le) e
      (by positivity) (mul_nonneg (invPower_pos h _).le (sq_nonneg _))).trans ?_
    rw [power_pow,mul_comm (invPower _ _),mul_assoc,invPower_mul]
    exact power_inv_bound h (by have := Θ.shape;omega)

end

/-! Probe count for the full test, and conversion back to its variance threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_probes (big : 120000000 ≤ t) (ord : j ≤ t^(99000*Θ.v)) :
    4*j ≤ t^(101200*Θ.v) ∧ j*t^(101200*Θ.v) ≤ t^(220000*Θ.v-1000*Θ.u) ∧
    j+1 ≤ t^(99000*Θ.v+1) := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by have := Θ.shape;omega)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by have := Θ.shape;omega)

  · rw [show ((99000*Θ.v+1):ℕ)=(99000*Θ.v)+1 by rfl,pow_succ']
    have v : 0 < t^(99000*Θ.v) := by positivity
    have m := Nat.mul_le_mul_right (t^(99000*Θ.v)) (by omega : 2 ≤ t)
    omega

theorem growing_rate (big : 120000000 ≤ t) :
    0 ≤ 2/power t (101200*Θ.v) ∧ 2/power t (101200*Θ.v) ≤ invPower t (100000*Θ.v) ∧
    10000000*invPower t 1500 ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have v := power_pos h (101200*Θ.v)
  refine ⟨by positivity,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact invPower_gain h (by have := Θ.shape;omega) (by norm_num)
  · have w : 10000000 ≤ (t:ℝ) := by exact_mod_cast (by omega : 10000000 ≤ t)
    have e : 10000000 ≤ power t 1 := by simpa [power] using w
    exact (mul_le_mul_of_nonneg_right e (invPower_pos h _).le).trans
      (power_inv_bound h (by decide))

end

/-! From tested covariances to the sign bound at the full order. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {z₁ : Finset D₀}

theorem FieldData.growing_sum (z : FieldData t p s B J K η)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (rank : finrank ℝ (extra P C) ≤ t^(indexDim-220000*Θ.v+4000*Θ.u))
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v))
    (en : ∑ j, ‖x j‖^2 ≤ 1) (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (flat : (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
      400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω))
    (test : Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ (scalars b₀ x)) :
    (finrank ℝ E:ℝ)*signLoss (power t (101200*Θ.v)) z₀ (Cᗮ.starProjection ∘ x) ≤
      invPower t 517 := by
  have pos := (Nat.zero_le _).trans_lt z.high
  have size : Fintype.card (Option Ω) ≤ t^(99000*Θ.v+1) := by
    rw [Fintype.card_option]
    exact (growing_probes z.big ord).2.2
  have count := (aligned_extra_count al g).trans rank
  have r := output_charge z.units pos pc cc al g support (scalar_harmonic b₀ x harm)
  let d := (finrank ℝ E:ℝ)
  let j := (Fintype.card (Option Ω):ℝ)
  let A := power t (indexDim-220000*Θ.v+4000*Θ.u)
  let R := power t (220000*Θ.v-3000*Θ.u)
  have h : 6000001 ≤ t := le_trans (by decide) z.big
  have ord₀ : (Fintype.card Ω:ℝ) ≤ j := by
    dsimp only [j]; rw [Fintype.card_option]; exact_mod_cast Nat.le_succ _
  have add : (finrank ℝ (extra P C):ℝ) ≤ A := Nat.cast_le.mpr rank
  have ce : ((z₀ᶜ ∩ z₁).card:ℝ) ≤ A := Nat.cast_le.mpr count
  have je : j ≤ A := Nat.cast_le.mpr (size.trans (Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega)))
  have fee (S : Finset (Option Ω)) :
      up (owed b₀ J K z₀ (scalars b₀ x) none) S ≤ 4*((R+j)*d⁻¹)^2/256 := by
    refine (r S).trans (smaller_cost (Nat.cast_pos.mpr pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) ce je (flat.trans (mul_le_mul_of_nonneg_left (add_le_add add ord₀) (by norm_num)))
      (rank_room h (b:=(indexDim-160*Θ.u)) (Nat.cast_le.mpr z.high.le) (by have := Θ.shape;omega)))
  obtain ⟨p,b,y⟩ := growing_rate z.big
  obtain ⟨l,c,w⟩ := growing_price z.big z.high.le size le_rfl p b
  obtain ⟨low,small⟩ := growing_dust z.big z.wide z.dim
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have v := close_uniform z.units pos test norm low w fee c l small (growing_tail z.big z.wide z.dim p c)
  exact (mul_le_mul_of_nonneg_left (option_sum b₀ x p al) (Nat.cast_nonneg _)).trans (v.trans y)

end

/-! The growing-order exclusion on a common pair of aligned spaces. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.high_residual (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) (rankTime t k η i) := by
  intro T en flat defect move
  by_contra! h
  obtain ⟨x,l,su,f,m,o,w⟩ := d.flat_tensor z ord h.le en flat defect move
  obtain ⟨pos,pa,ta,ti,cl⟩ := d.time_cost z (by omega)
  have tp := z.room.1
  have big := z.big
  have bound := mul_le_mul_of_nonneg_right
    (tower_big (by omega : 6000001 ≤ t) 20 (by decide)) pos
  have m₁ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      tower t 20*rankTime t k η i by linarith only [bound,pos])
  have m₂ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      pairScale t * rankTime t k η i by
    linarith only [pos,mul_le_mul_of_nonneg_right (pair_room z.big z.wide).1 pos])
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have test := d.many_tests z stop ext fix al norm
    (fun V hv => scalar_motion b₀ x (rowBasis Ω D₀) V _ (m₁ V hv))
  have up := z.growing_sum d.field ext.field al g (extra_count tp ext.added) ord l su f (o C) test
  have first := m₂.relax (pa.trans (ta.trans (ti.trans cl)))
  obtain ⟨pad,fee,_⟩ := growing_probes z.big ord
  exact (z.sign_criterion (d.keep tp le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    (pow_pos tp _) (Nat.pow_le_pow_right tp (by have := Θ.shape;omega)) fee pad ext.rank
    (fun V hv => (fix V hv).trans (ti.trans cl)) al l w (first.first l) first.tracks).not_ge up

end

/-! Removing one slot for the original alphabet, at all required orders using a single basis. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

def ReductionAt (b₀ : OrthonormalBasis D₀ ℝ E)
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (t : ℕ) (μ δ : ℝ) : Prop :=
  ∀ {Ω F : Type} [Fintype Ω] [DecidableEq Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], Fintype.card Ω ≤ t^(99000*Θ.v) →
      ∀ c₀ : OrthonormalBasis (Ω → D₀) ℝ F,
        Removal b₀ c₀ s B (inserts b₀ c₀ J K) Q t μ δ

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.full_removal (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (cap : Captures (relatives s B) id (t^(indexDim-360*Θ.u)) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ReductionAt b₀ s B J K Q t (clockAt t η k) δ := by
  intro Ω F _ _ _ _ _ ord c T ε en mo ep cost
  have st := inserts_stable b₀ c z.left z.right
  refine z.one_removal (stay z.ne _) ord st ?_ cap dp le_rfl
    (z.later (by omega : k ≤ t)).2.1 en mo ep cost
  intro Y n f l m
  have price := (rank_range (k:=k) z.big z.room.2.1.le d.step.le).1
  exact d.high_residual z stop ext fix al g ord c Y n f l
    (fun V hv => (m V (rel_sub d.sub.1 hv)).trans price)

theorem FieldData.full_removal (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (cap : Captures (relatives s B) id (t^(indexDim-360*Θ.u)) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ReductionAt b s B J K Q t (clockAt t η k) δ := by
  have : NeZero (finrank ℝ E) := ⟨(lt_of_le_of_lt (Nat.zero_le _) z.high).ne'⟩
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^(indexDim+3992*Θ.u))
  obtain ⟨C,ext,fix,_⟩ := d.tight z le_rfl (by omega)
  obtain ⟨b,a,e,x,y⟩ := align_two ext.le
  exact ⟨b,d.full_removal z stop ext fix x y cap dp⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations
