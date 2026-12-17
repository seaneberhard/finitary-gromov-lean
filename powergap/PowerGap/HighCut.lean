/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.InvRoot

/-! At a polynomial threshold we can simultaneously cut and normalize the nonzero spectrum with controlled commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {D Q : E →L[ℝ] E} {g : ℝ}

structure HighCut (D : E →L[ℝ] E) (P : Submodule ℝ E) (Q : E →L[ℝ] E) (g : ℝ) : Prop where
  adj : adjoint Q = Q
  bound : ‖Q‖ ≤ g⁻¹
  normalize : Q * D * Q = P.starProjection
  support : Q * P.starProjection = Q
  lower : ‖D * Pᗮ.starProjection‖ ≤ (finrank ℝ E : ℝ)*g
  proj : ∀ X, ‖P.starProjection * X - X * P.starProjection‖ ≤
    (finrank ℝ E : ℝ)^2 * (g⁻¹*‖D*X-X*D‖)
  multiplier : ∀ X, ‖Q * X - X * Q‖ ≤
    (finrank ℝ E : ℝ)^2 * ((g^3)⁻¹*‖D*X-X*D‖)

theorem HighCut.commutes (h : HighCut D P Q g) {X : E →L[ℝ] E} (comm : D*X = X*D) :
    Q*X = X*Q := by
  simpa [comm,sub_eq_zero] using h.multiplier X

theorem HighCut.compatible (h : HighCut D P Q g) {X : E →L[ℝ] E} (comm : D*X = X*D) :
    P.starProjection*X = X*P.starProjection := by
  simpa [comm,sub_eq_zero] using h.proj X

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : OrthonormalBasis ι ℝ E}
  {a : ι → ℝ} {s : Finset ι}

theorem roots_normalize (h : Diagonal b D a) (hi : ∀ i ∈ s, 0 < a i) :
    basisOp b (roots s a) * D * basisOp b (roots s a) = (axis b s).starProjection := by
  refine basis_ext b fun i => ?_
  change basisOp b (roots s a) (D (basisOp b (roots s a) (b i))) = _
  rw [basisOp_apply,map_smul,h.eval,map_smul,map_smul,basisOp_apply,axis_proj]
  by_cases u : i ∈ s
  · have ap := hi i u
    have hp := Real.sqrt_pos.mpr ap
    rw [roots,ite_eq_left u,ite_eq_left u,smul_smul,smul_smul]
    congr 1
    field_simp
    nlinarith [Real.sq_sqrt ap.le]
  simp [roots,u]

theorem roots_support (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (a : ι → ℝ) :
    basisOp b (roots s a) * (axis b s).starProjection = basisOp b (roots s a) := by
  refine basis_ext b fun i => ?_
  change basisOp b (roots s a) ((axis b s).starProjection (b i)) = _
  rw [axis_proj,map_smul,basisOp_apply]
  by_cases u : i ∈ s <;> simp [roots,u]

theorem roots_low (h : Diagonal b D a) (p : 0 < g) (nn : ∀ i, 0 ≤ a i)
    (hi : ∀ i ∉ s, a i ≤ (finrank ℝ E : ℝ)*g) :
    ‖D * (axis b s)ᗮ.starProjection‖ ≤ (finrank ℝ E : ℝ)*g := by
  apply signed_diagonal_bound b b _ (fun i => if i ∈ s then 0 else a i) _ (by positivity)
  · intro i
    split
    · rw [abs_zero]; positivity
    · rw [abs_of_nonneg (nn _)]
      exact hi _ (by assumption)
  · intro i
    change D ((axis b s)ᗮ.starProjection (b i)) = _
    rw [starProjection_orthogonal_val,axis_proj,map_sub,map_smul,h.eval]
    split <;> simp

omit [DecidableEq ι] in
theorem Diagonal.high_cut (h : Diagonal b D a) (p : 0 < g) (small : g ≤ 1)
    (nn : ∀ i, 0 ≤ a i) :
    ∃ (P : Submodule ℝ E) (Q : E →L[ℝ] E), HighCut D P Q g := by
  classical
  obtain ⟨c,cp,cb,gap⟩ := empty_bin a p
  let s : Finset ι := {i | c < a i}
  have above (i) (hi : i ∈ s) : c+g ≤ a i :=
    (gap i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
  have below (i) (hi : i ∉ s) : a i ≤ c :=
    le_of_not_gt fun x => hi (mem_filter.mpr ⟨mem_univ _,x⟩)
  have lo (i) (hi : i ∈ s) : g ≤ a i := (le_add_of_nonneg_left cp).trans (above _ hi)
  have sep : Separated s a g := by
    intro i hi j hj
    exact le_trans (by linarith [above _ hi,below _ hj] : g ≤ a i-a j) (le_abs_self _)
  have eq : Fintype.card ι = finrank ℝ E := (finrank_eq_card_basis b.toBasis).symm
  have f := basis_diagonal b (roots s a)
  refine ⟨axis b s,basisOp b (roots s a),f.adj,?_,roots_normalize h
    (fun i hi => p.trans_le (lo _ hi)),roots_support _ _ _,?_,?_,?_⟩
  · exact signed_diagonal_bound b b _ _ f.eval (by positivity) (roots_bound p small lo)
  · rw [eq] at cb
    exact roots_low h p nn fun i hi => (below _ hi).trans cb
  · intro X
    rw [← eq]
    exact h.cut sep p le_rfl
  · intro X
    rw [← eq]
    exact h.functional f (by positivity) (roots_lip p small sep lo) le_rfl

open scoped RealInnerProductSpace

theorem gram_diagonal {Y : E →L[ℝ] E} :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (a : Fin (finrank ℝ E) → ℝ),
      Diagonal b (adjoint Y*Y) a ∧ ∀ i, 0 ≤ a i := by
  have sym : (adjoint Y*Y).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adjoint Y (Y x),y⟫ = ⟪x,adjoint Y (Y y)⟫
    rw [adjoint_inner_left,adjoint_inner_right]
  obtain ⟨v,d,e⟩ := exists_diagonal sym
  refine ⟨v,d,e,fun i => ?_⟩
  have n := real_inner_self_nonneg (x := Y (v i))
  rw [← Y.adjoint_inner_left] at n
  change 0 ≤ ⟪(adjoint Y*Y) (v i),v i⟫ at n
  rwa [e.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
    v.orthonormal.norm_eq_one,one_pow,mul_one] at n

theorem gram_cut (Y : E →L[ℝ] E) (p : 0 < g) (small : g ≤ 1) :
    ∃ (P : Submodule ℝ E) (Q : E →L[ℝ] E), HighCut (adjoint Y*Y) P Q g := by
  obtain ⟨v,d,h,n⟩ := gram_diagonal (Y := Y)
  exact h.high_cut p small n

end BGT.Gap.Power.Rotations
