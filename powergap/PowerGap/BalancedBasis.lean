/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BasisAverage
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Choose an orthonormal basis adapted to an average before identifying the exceptional set. A two-dimensional rotation makes one diagonal zero while fixing all existing zeros. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : Type} [Fintype I] {f : F → ℝ} {i j : I}

theorem basis_zero_step (c : Continuous f) (e : OrthonormalBasis I ℝ F)
    (lo : f (e i) < 0) (hi : 0 < f (e j)) :
    ∃ b : OrthonormalBasis I ℝ F, f (b i) = 0 ∧ ∀ k, f (e k) = 0 → b k = e k := by
  classical
  have ne : i ≠ j := fun h => (lo.trans hi).ne (by rw [h])
  let x (t : ℝ) := (1-t) • e i + t • e j
  have u (t : ℝ) : x t ≠ 0 := by
    intro h
    have a := congrArg (fun w => ⟪w,e i⟫) h
    have b := congrArg (fun w => ⟪w,e j⟫) h
    simp [x,inner_add_left,real_inner_smul_left,e.inner_eq_ite,ne,ne.symm] at a b
    linarith
  let y (t : ℝ) := ‖x t‖⁻¹ • x t
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := (cx.norm.inv₀ fun t => norm_ne_zero_iff.mpr (u t)).smul cx
  have start : y 0 = e i := by simp [y,x,e.orthonormal.norm_eq_one]
  have stop : y 1 = e j := by simp [y,x,e.orthonormal.norm_eq_one]
  have mid : (0:ℝ) ∈ Set.Icc ((f ∘ y) 0) ((f ∘ y) 1) := by
    rw [Function.comp_apply,Function.comp_apply,start,stop]
    exact ⟨lo.le,hi.le⟩
  obtain ⟨t,_,zero⟩ := intermediate_value_Icc zero_le_one (c.comp cy).continuousOn mid
  let U := (ℝ ∙ (e i-y t))ᗮ.reflection
  refine ⟨e.map U,?_,?_⟩
  · have norm : ‖e i‖ = ‖y t‖ := by
      rw [e.orthonormal.norm_eq_one]
      unfold y
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (u t))]
    rw [OrthonormalBasis.map_apply,show U (e i) = y t from reflection_sub norm]
    exact zero
  intro k z
  have ik : i ≠ k := fun h => lo.ne (by rwa [h])
  have jk : j ≠ k := fun h => hi.ne' (by rwa [h])
  rw [OrthonormalBasis.map_apply]
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
  simp [y,x,inner_add_left,real_inner_smul_left,e.inner_eq_ite,ik,jk]

theorem balanced_basis (c : Continuous f) (start : OrthonormalBasis I ℝ F)
    (total : ∀ b : OrthonormalBasis I ℝ F, 0 ≤ ∑ i, f (b i)) :
    ∃ b : OrthonormalBasis I ℝ F, ∀ i, 0 ≤ f (b i) := by
  classical
  let supp (b : OrthonormalBasis I ℝ F) := Finset.univ.filter (fun i => f (b i) ≠ 0)
  have ex : ∃ n, ∃ b : OrthonormalBasis I ℝ F, (supp b).card = n := ⟨_,start,rfl⟩
  obtain ⟨e,he⟩ := Nat.find_spec ex
  refine ⟨e,fun i => ?_⟩
  by_contra! lo
  have pos : ∃ j, 0 < f (e j) := by
    by_contra! h
    have a := sum_lt_sum (s := Finset.univ) (f := fun j => f (e j)) (g := fun _ => (0:ℝ))
      (fun j _ => h j) ⟨i,mem_univ _,lo⟩
    rw [sum_const_zero] at a
    exact a.not_ge (total e)
  obtain ⟨j,hi⟩ := pos
  obtain ⟨b,zero,keep⟩ := basis_zero_step c e lo hi
  have less : supp b ⊂ supp e := by
    constructor
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
      exact (mem_filter.mp hk).2 (by rw [keep k z,z])
    · intro h
      exact (mem_filter.mp (h (show i ∈ supp e from mem_filter.mpr ⟨mem_univ _,lo.ne⟩))).2 zero
  exact (card_lt_card less).not_ge (he.le.trans (Nat.find_min' ex ⟨b,rfl⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [Nontrivial F]
  {t : ℕ} {L : F →ₗᵢ[ℝ] E} {a : Finset (Rot E)}

theorem basis_balance (high : ∀ V ∈ a, testBias t/2 ≤ partTrace L V) :
    ∃ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∀ i,
      (a.card:ℝ)*(testBias t/2) ≤ ∑ V ∈ a, ⟪V (L (e i)),L (e i)⟫ := by
  let f (x : F) := (∑ V ∈ a, ⟪V (L x),L x⟫) - (a.card:ℝ)*(testBias t/2)
  have c : Continuous f := by unfold f; fun_prop
  have h (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) : 0 ≤ ∑ i, f (b i) := by
    simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_nonneg.mpr (le_trans (by apply le_of_eq; ring) (basis_total b high))
  obtain ⟨e,m⟩ := balanced_basis c (stdOrthonormalBasis ℝ F) h
  exact ⟨e,fun i => sub_nonneg.mp (m i)⟩

omit [FiniteDimensional ℝ E] in
theorem balanced_success (big : 6000001 ≤ t) (e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F)
    (h : ∀ i, (a.card:ℝ)*(testBias t/2) ≤ ∑ V ∈ a, ⟪V (L (e i)),L (e i)⟫)
    {M : Finset (Fin (finrank ℝ F))} (small : (M.card:ℝ) ≤ dR F*(1/16)) :
    ∃ i ∉ M, ∃ b ⊆ a, a.card ≤ testFactor t*b.card ∧ ∀ V ∈ b, Kept t L (e i) V := by
  have p := test_bias_pos big
  have d : 0 < dR F := Nat.cast_pos.mpr finrank_pos
  have u : ∃ i, i ∉ M := by
    by_contra! all
    have eq := eq_univ_of_forall all
    rw [eq,card_univ,Fintype.card_fin] at small
    change dR F ≤ _ at small
    linarith
  obtain ⟨i,m⟩ := u
  have v := (mul_le_mul_of_nonneg_left (show 3*testBias t/8 ≤ testBias t/2 by linarith)
    (Nat.cast_nonneg a.card)).trans (h i)
  obtain ⟨b,k,r,ok⟩ := many_above (s := a)
    (fun V _ => basis_test_le L (e i) (e.orthonormal.norm_eq_one i) V)
    (show 0 ≤ testBias t/3 by positivity) v
  exact ⟨i,m,b,k,basis_price big r,ok⟩

end Sketch
end BGT.Gap.Power.Rotations
