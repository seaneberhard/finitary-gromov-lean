/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndPartialOverlap
public import PowerGap.TightEndThreeSlots

/-! Compute the mean square deviation of each sum over monochromatic blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

def colorCell (S : I → Finset J) (a : Fin 5) (f : J → Fin 5) : Finset I :=
  univ.filter fun i => ∀ j ∈ S i, f j = a

theorem color_disjoint {a b : Fin 5} {f : J → Fin 5} {i j : I} (ne : a ≠ b)
    (p : i ∈ colorCell S a f) (r : j ∈ colorCell S b f) : Disjoint (S i) (S j) := by
  apply disjoint_left.mpr
  intro k u v
  exact ne (((mem_filter.mp p).2 k u).symm.trans ((mem_filter.mp r).2 k v))

theorem paint_product (s t : Finset J) (a : Fin 5) :
    (univ.expect fun f =>
      (painted s a f-paintMean s.card)*(painted t a f-paintMean t.card)) = paintCov s t := by
  simp only [sub_mul,mul_sub,paint_union,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,paint_mean,paintCov]
  ring

omit [FiniteDimensional ℝ E] in
theorem cell_deviation (a : Fin 5) (f : J → Fin 5) (g : I → E)
    (sz : ∀ i, (S i).card = h) :
    (∑ i ∈ colorCell S a f, g i)-paintMean h • (∑ i, g i) =
      ∑ i, (painted (S i) a f-paintMean (S i).card) • g i := by
  simp only [sub_smul,sum_sub_distrib,sz,← smul_sum]
  rw [colorCell,sum_filter]
  simp only [painted,ite_smul,one_smul,zero_smul]

omit [FiniteDimensional ℝ E] in
theorem paint_variance (a : Fin 5) (g : I → E)
    (sz : ∀ i, (S i).card = h) :
    (univ.expect fun f =>
      ‖(∑ i ∈ colorCell S a f, g i)-paintMean h • (∑ i, g i)‖^2) =
      ∑ i, ∑ j, paintCov (S i) (S j) * ⟪g i,g j⟫ := by
  simp only [cell_deviation _ _ g sz,← real_inner_self_eq_norm_sq,sum_inner,
    inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc,expect_sum_comm,
    ← expect_mul,paint_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (_ * ·) (real_inner_comm (g i) (g j))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Choose one coloring for which all five partial sums act almost by the same scalar on the chosen vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem paint_good (A : I → E →L[ℝ] E) (p : 0 ≤ c) (sz : ∀ i, (S i).card = h)
    (e : (∑ i, A i) x = c • x)
    (b : ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ θ*c)
    (large : 10^20*θ ≤ c) :
    ∃ f : J → Fin 5, ∀ a : Fin 5,
      ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖ ≤ c/10^9 := by
  let err (a : Fin 5) (f : J → Fin 5) :=
    ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖^2
  have each (a : Fin 5) : univ.expect (err a) ≤ θ*c := by
    have m := paint_variance a (fun i => A i x) sz
    simp only [← sum_apply,e,smul_smul] at m
    exact m.le.trans b
  obtain ⟨f,a⟩ := mean_witness (fun f => ∑ i, err i f)
  rw [expect_sum_comm] at a
  have z := a.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  refine ⟨f,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  refine (single_le_sum (f := fun b => err b f) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (z.trans ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right large p,sq_nonneg c]

omit [FiniteDimensional ℝ E] in
theorem paint_single [DecidableEq I] (p : PosFamily A θ)
    (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x) :
    ∑ i, ∑ j, paintCov ({i} : Finset I) {j}*⟪A i x,A j x⟫ ≤ θ*c := by
  refine le_trans (sum_le_sum fun i _ => ?_) (p.energy one e)
  rw [sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (paint_bounds _ _).2
  · intro j _ ne
    rw [paint_zero (disjoint_singleton.mpr (Ne.symm ne)),zero_mul]
  simp

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Control a fifth power using a common approximate eigenvector for five positive partial sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem fifth_step {T : E →L[ℝ] E} {y : E} {b : ℝ} (cp : 0 ≤ c)
    (bp : 0 ≤ b) (bc : b ≤ c) (h : ‖T‖ ≤ c) (one : ‖T x-b • x‖ ≤ c/10^9)
    {k : ℕ} (v : ‖y-b^k • x‖ ≤ k*c^k/10^9) :
    ‖T y-b^(k+1) • x‖ ≤ (↑(k+1:ℕ):ℝ)*c^(k+1)/10^9 := by
  rw [show T y-b^(k+1) • x = T (y-b^k • x)+b^k • (T x-b • x) by
    rw [map_sub,map_smul,smul_sub,smul_smul,pow_succ]; abel]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((T.le_opNorm _).trans
    (mul_le_mul h v (norm_nonneg _) cp)) (show _ ≤ c^k*(c/10^9) from ?_)) ?_)
  · rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _)]
    exact mul_le_mul (pow_le_pow_left₀ bp bc k) one (norm_nonneg _) (pow_nonneg cp _)
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem fifth_product {W X Y Z V : E →L[ℝ] E} {b : ℝ} (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (lo : c ≤ 25*b) (bc : b ≤ c)
    (w : ‖W‖ ≤ c) (u : ‖X‖ ≤ c) (y : ‖Y‖ ≤ c) (z : ‖Z‖ ≤ c) (v : ‖V‖ ≤ c)
    (aw : ‖W x-b • x‖ ≤ c/10^9) (ax : ‖X x-b • x‖ ≤ c/10^9)
    (ay : ‖Y x-b • x‖ ≤ c/10^9) (az : ‖Z x-b • x‖ ≤ c/10^9)
    (av : ‖V x-b • x‖ ≤ c/10^9) :
    c^5 ≤ 10^8*‖W*(X*(Y*(Z*V)))‖ := by
  have bp : 0 ≤ b := by linarith only [lo,cp]
  have o := fifth_step (k := 0) (y := x) cp bp bc v av (by simp)
  have a := fifth_step cp bp bc z az o
  have e := fifth_step cp bp bc y ay a
  have d := fifth_step cp bp bc u ax e
  have g := fifth_step cp bp bc w aw d
  have f := (norm_le_norm_sub_add (b^5 • x) (W (X (Y (Z (V x)))))).trans
    (add_le_add (by rw [norm_sub_rev]) ((W*(X*(Y*(Z*V)))).le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _),n] at f
  norm_num at f g
  linarith only [f,g,pow_le_pow_left₀ cp lo 5,pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Expanding the five sums gives products on disjoint supports, even when a summand uses two slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem paint_product_le (f : J → Fin 5) (pd : 0 ≤ δ)
    (distinct : ∀ i j k l m,
      Disjoint (S i) (S j) → Disjoint (S i) (S k) → Disjoint (S j) (S k) →
      Disjoint (S i) (S l) → Disjoint (S j) (S l) → Disjoint (S k) (S l) →
      Disjoint (S i) (S m) → Disjoint (S j) (S m) → Disjoint (S k) (S m) →
      Disjoint (S l) (S m) → ‖A i * (A j * (A k * (A l * A m)))‖ ≤ δ) :
    ‖(∑ i ∈ colorCell S 0 f, A i) * ((∑ j ∈ colorCell S 1 f, A j) *
      ((∑ k ∈ colorCell S 2 f, A k) * ((∑ l ∈ colorCell S 3 f, A l) *
      ∑ m ∈ colorCell S 4 f, A m)))‖ ≤ (Fintype.card I:ℝ)^5*δ := by
  simp only [sum_mul,mul_sum]
  refine le_trans ?_ (show (∑ _m ∈ colorCell S 4 f, ∑ _l ∈ colorCell S 3 f,
    ∑ _k ∈ colorCell S 2 f, ∑ _j ∈ colorCell S 1 f, ∑ _i ∈ colorCell S 0 f, δ) ≤
    (Fintype.card I:ℝ)^5*δ from ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => distinct i j k l m
      (color_disjoint (by decide) hi hj) (color_disjoint (by decide) hi hk)
      (color_disjoint (by decide) hj hk) (color_disjoint (by decide) hi hl)
      (color_disjoint (by decide) hj hl) (color_disjoint (by decide) hk hl)
      (color_disjoint (by decide) hi hm) (color_disjoint (by decide) hj hm)
      (color_disjoint (by decide) hk hm) (color_disjoint (by decide) hl hm))
  simp only [sum_const,nsmul_eq_mul]
  rw [show (Fintype.card I:ℝ)^5*δ = (Fintype.card I:ℝ)*(Fintype.card I*
    (Fintype.card I*(Fintype.card I*(Fintype.card I*δ)))) by ring]
  gcongr <;> exact card_le_univ _

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! View two overlapping groups of slots in coordinates indexed by their intersection, their two differences, and their common complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

def fourParts (s t : Finset I) (D : Type) :
    (I → D) ≃ (↥(s ∩ t) → D) × (↥(s \ t) → D) × (↥(t \ s) → D) × (↥((s ∪ t)ᶜ) → D) where
  toFun x := (fun i => x i,fun i => x i,fun i => x i,fun i => x i)
  invFun p i := if h : i ∈ s then
      if k : i ∈ t then p.1 ⟨i,mem_inter.mpr ⟨h,k⟩⟩
      else p.2.1 ⟨i,mem_sdiff.mpr ⟨h,k⟩⟩
    else if k : i ∈ t then p.2.2.1 ⟨i,mem_sdiff.mpr ⟨k,h⟩⟩
      else p.2.2.2 ⟨i,mem_compl.mpr (fun u => (mem_union.mp u).elim h k)⟩
  left_inv x := by funext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [h,k]
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      obtain ⟨h,k⟩ := mem_inter.mp i.property
      simp [h,k]
    · funext i
      obtain ⟨h,k⟩ := mem_sdiff.mp i.property
      simp [h,k]
    · funext i
      obtain ⟨h,k⟩ := mem_sdiff.mp i.property
      simp [h,k]
    funext i
    have h := mem_compl.mp i.property
    simp only [mem_union,not_or] at h
    simp [h.1,h.2]

variable {X : Type}

def west (e : X ≃ U × A × B × C) : X ≃ (U × A) × B × C where
  toFun x := (((e x).1,(e x).2.1),(e x).2.2)
  invFun p := e.symm (p.1.1,p.1.2,p.2)
  left_inv x := e.symm_apply_apply _
  right_inv p := by simp

def east (e : X ≃ U × A × B × C) : X ≃ (U × B) × A × C where
  toFun x := (((e x).1,(e x).2.2.1),(e x).2.1,(e x).2.2.2)
  invFun p := e.symm (p.1.1,p.2.1,p.1.2,p.2.2)
  left_inv x := e.symm_apply_apply _
  right_inv p := by simp

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Changing the order of the four parts gives the three splittings required for the intersection estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D : Type} [Fintype I] [DecidableEq I]

theorem cooperates_common (s t : Finset I) :
    Cooperates (s ∩ t) (fourParts s t D) := by
  intro x y
  apply (fourParts s t D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    exact ite_eq_left i.property
  · funext i
    exact ite_eq_right fun u => (mem_sdiff.mp i.property).2 (mem_inter.mp u).2
  · funext i
    exact ite_eq_right fun u => (mem_sdiff.mp i.property).2 (mem_inter.mp u).1
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_left _ (mem_inter.mp u).1)

theorem cooperates_west (s t : Finset I) :
    Cooperates s (west (fourParts s t D)) := by
  intro x y
  apply (west (fourParts s t D)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i
    exact ite_eq_left (mem_inter.mp i.property).1
  · funext i
    exact ite_eq_left (mem_sdiff.mp i.property).1
  · funext i
    exact ite_eq_right (mem_sdiff.mp i.property).2
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_left _ u)

theorem cooperates_east (s t : Finset I) :
    Cooperates t (east (fourParts s t D)) := by
  intro x y
  apply (east (fourParts s t D)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i
    exact ite_eq_left (mem_inter.mp i.property).2
  · funext i
    exact ite_eq_left (mem_sdiff.mp i.property).1
  · funext i
    exact ite_eq_right (mem_sdiff.mp i.property).2
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_right _ u)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A Hilbert–Schmidt bound for the product of two different contractions. The right hand side charges the two quadratic forms once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mixed_cauchy (f : X → ℝ) (g : Y → ℝ) (h : X → Y → ℝ)
    (p : 0 ≤ θ) (cap : ∑ x, ∑ y, (h x y)^2 ≤ θ^2) :
    2*(∑ x, ∑ y, h x y * (f x * g y)) ≤
      θ*((∑ x, (f x)^2)+(∑ y, (g y)^2)) := by
  have k := sum_mul_sq_le_sq_mul_sq (univ : Finset (X × Y))
    (fun z => h z.1 z.2) (fun z => f z.1 * g z.2)
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at k
  have a := k.trans (mul_le_mul_of_nonneg_right cap
    (by positivity : 0 ≤ (∑ x, (f x)^2)*(∑ y, (g y)^2)))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [a,mul_nonneg (sq_nonneg θ)
    (sq_nonneg ((∑ x, (f x)^2)-(∑ y, (g y)^2)))]

variable {Z T : Type} [Fintype Z] [Fintype T]

theorem crossing (f : B → Z → ℝ) (g : A → T → ℝ)
    (k : A → Z → B → T → ℝ) (p : 0 ≤ θ)
    (cap : ∑ a, ∑ z, ∑ b, ∑ t, k a z b t ^ 2 ≤ θ^2) :
    2*(∑ a, ∑ b, ∑ z, ∑ t, k a z b t * (f b z * g a t)) ≤
      θ*((∑ b, ∑ z, (f b z)^2)+(∑ a, ∑ t, (g a t)^2)) := by
  have h : ∑ b, ∑ z, ∑ a, ∑ t, k a z b t ^ 2 ≤ θ^2 := by
    rw [sum_comm]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    exact cap
  have u := mixed_cauchy (fun x : B × Z => f x.1 x.2)
    (fun y : A × T => g y.1 y.2)
    (fun x y => k y.1 x.2 x.1 y.2) p (by simpa only [Fintype.sum_prod_type])
  simp only [Fintype.sum_prod_type] at u
  refine le_trans (le_of_eq ?_) u
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Factor a lifted marginal as a contraction and its adjoint. The quadratic form is the squared norm of the contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

def reduceRow (d : (I → D) ≃ X × Y) (v : (I → D) → E)
    (f : Rows (I → D) E) (y z : Y) :=
  ∑ a, ⟪v (d.symm (a,z)),f (d.symm (a,y))⟫

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] [Fintype D] [Fintype Y] in
theorem reduceRow_def (v : (I → D) → E) (f : Rows (I → D) E) (y z : Y) :
    reduceRow d v f y z = ∑ a, ⟪v (d.symm (a,z)),f (d.symm (a,y))⟫ := rfl

theorem reduced_row (h : Cooperates s d) (v : (I → D) → E)
    (f : Rows (I → D) E) (a : X) (y : Y) :
    block v s f (d.symm (a,y)) =
      ∑ z, reduceRow d v f y z • v (d.symm (a,z)) := by
  rw [block_row h,sum_comm]
  simp only [reduceRow,Finset.sum_smul]

theorem reduced_energy (h : Cooperates s d) (v : (I → D) → E)
    (f : Rows (I → D) E) :
    ⟪block v s f,f⟫ = ∑ y, ∑ z, reduceRow d v f y z ^ 2 := by
  rw [block_form h (EuclideanSpace.basisFun X ℝ)]
  simp only [raw_energy,tile,pack_inner,reduceRow]

theorem overlap_mass (h : Cooperates s d) (v : (I → D) → E) :
    ⟪block v s (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ =
      ∑ y, ∑ z, (∑ a, ⟪v (d.symm (a,y)),v (d.symm (a,z))⟫)^2 := by
  rw [reduced_energy h,sum_comm]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The cost of the mixed contraction equals the purity on the common slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

def mixGram (e : (I → D) ≃ U × A × B × C) (v : (I → D) → E)
    (a : A) (z : B × C) (b : B) (w : A × C) :=
  ∑ u, ⟪v (e.symm (u,a,z)),v (e.symm (u,w.1,b,w.2))⟫

theorem mixGram_sq (h : Cooperates (s ∩ t) e) (v : (I → D) → E) :
    ∑ a, ∑ z, ∑ b, ∑ w, mixGram e v a z b w ^ 2 =
      ⟪block v (s ∩ t) (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ := by
  rw [overlap_mass h]
  simp only [Fintype.sum_prod_type,mixGram]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Expand the inner product of the two marginals at fixed values of the three outside coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

theorem cross_one (hs : Cooperates s (west e)) (ht : Cooperates t (east e))
    (v : (I → D) → E) (f : Rows (I → D) E) (a : A) (b : B) (c : C) :
    ∑ u, ⟪block v s f (e.symm (u,a,b,c)),block v t f (e.symm (u,a,b,c))⟫ =
      ∑ z, ∑ w, mixGram e v a z b w *
        (reduceRow (west e) v f (b,c) z * reduceRow (east e) v f (a,c) w) := by
  have westrow (u : U) : block v s f (e.symm (u,a,b,c)) =
      ∑ z, reduceRow (west e) v f (b,c) z • v (e.symm (u,a,z)) :=
    reduced_row hs v f (u,a) (b,c)
  have eastrow (u : U) : block v t f (e.symm (u,a,b,c)) =
      ∑ w, reduceRow (east e) v f (a,c) w • v (e.symm (u,w.1,b,w.2)) :=
    reduced_row ht v f (u,b) (a,c)
  simp only [westrow,eastrow,sum_inner,real_inner_smul_left]
  simp only [inner_sum,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mixGram,sum_mul]
  exact sum_congr rfl fun u _ => by ring

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! For two cuts the off-diagonal term is bounded by the square root of the purity on the intersection times the two energies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {e : (I → D) ≃ U × A × B × C} {d : (I → D) ≃ X × Y}

theorem cross_all (hs : Cooperates s (west e)) (ht : Cooperates t (east e))
    (v : (I → D) → E) (f : Rows (I → D) E) :
    ⟪block v s f,block v t f⟫ =
      ∑ c, ∑ a, ∑ b, ∑ z, ∑ w, mixGram e v a z b w *
        (reduceRow (west e) v f (b,c) z * reduceRow (east e) v f (a,c) w) := by
  rw [PiLp.inner_apply,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => cross_one hs ht v f a b c

theorem crossed_blocks (p : 0 ≤ θ)
    (cap : ⟪block v (s ∩ t) (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ ≤ θ^2)
    (f : Rows (I → D) E) :
    2*⟪block v s f,block v t f⟫ ≤ θ*(⟪block v s f,f⟫+⟪block v t f,f⟫) := by
  let e := fourParts s t D
  have hs := cooperates_west (D := D) s t
  have ht := cooperates_east (D := D) s t
  have h := (mixGram_sq (cooperates_common (D := D) s t) v).le.trans cap
  rw [cross_all hs ht,reduced_energy hs,reduced_energy ht]
  conv_rhs =>
    arg 2
    arg 1
    rw [Fintype.sum_prod_type,sum_comm]
  conv_rhs =>
    arg 2
    arg 2
    rw [Fintype.sum_prod_type,sum_comm]
  rw [← sum_add_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun c _ => crossing (fun b => reduceRow (west e) v f (b,c))
    (fun a => reduceRow (east e) v f (a,c)) (mixGram e v) p h

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! For different pairs sharing a slot the cost is controlled by the operator norm on that single slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

theorem meet_eq_one {a b : SlotPair I} (h : b ∈ meets a) (ne : a ≠ b) :
    ∃ i, a.val ∩ b.val = {i} := by
  have q := (mem_powersetCard.mp a.property).2
  have r := (mem_powersetCard.mp b.property).2
  have strict : a.val ∩ b.val ⊂ a.val := by
    refine ⟨inter_subset_left,fun s => ne (Subtype.ext ?_)⟩
    exact eq_of_subset_of_card_le (s.trans inter_subset_right) (by omega)
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have p := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  have l := card_lt_card strict
  exact card_eq_one.mp (by omega)

omit [FiniteDimensional ℝ E] [DecidableEq I] [Fintype I] in
theorem family_test {A : I → E →L[ℝ] E} (p : PosFamily A θ) (i : I)
    (x : E) (n : ‖x‖ ≤ 1) (tp : 0 ≤ θ) :
    ⟪A i x,x⟫ ≤ θ := by
  have y := (real_inner_le_norm (A i x) x).trans
    (mul_le_of_le_one_right (norm_nonneg _) n)
  have a := (pow_le_pow_left₀ ((p i).2.1 x) y 2).trans ((p i).2.2 x)
  by_contra! h
  rw [sq] at a
  exact (mul_lt_mul_of_pos_right h (tp.trans_lt h)).not_ge a

theorem meet_cap (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tp : 0 ≤ θ) (p : 0 ≤ δ) (fit : θ ≤ δ^2) (a c : SlotPair I)
    (h : c ∈ meets a) (ne : a ≠ c) (f : Rows (I → D) E) :
    2*⟪block v a.val f,block v c.val f⟫ ≤
      δ*(⟪block v a.val f,f⟫+⟪block v c.val f,f⟫) := by
  obtain ⟨i,e⟩ := meet_eq_one h ne
  refine crossed_blocks p ?_ f
  rw [e]
  exact (family_test (one_family b cap) i _ (rows_small norm) tp).trans fit

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Distinct pairs sharing a slot pay only the square root of the norm bound for that slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem paint_pairs {B : SlotPair J → E →L[ℝ] E} (p : PosFamily B 1)
    (one : ‖x‖ = 1) (e : (∑ i, B i) x = c • x) (tp : 0 ≤ θ)
    (near : ∀ i j, j ∈ meets i → i ≠ j → ∀ y,
      2*⟪B i y,B j y⟫ ≤ θ*(⟪B i y,y⟫+⟪B j y,y⟫)) :
    ∑ i, ∑ j, paintCov i.val j.val*⟪B i x,B j x⟫ ≤
      (1+θ*(2*(Fintype.card J:ℝ)))*c := by
  have z := partial_overlap meets meets_count meets_sym
    (fun i => ⟪B i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => paintCov i.val j.val*⟪B i x,B j x⟫) (le_refl 0) tp
    (fun i => by
      rw [real_inner_self_eq_norm_sq]
      exact (mul_le_of_le_one_left (sq_nonneg _) (paint_bounds _ _).2).trans
        (by simpa only [one_mul] using (p i).2.2 x))
    (fun i j h n => by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (near i j h n x) (paint_bounds _ _).1).trans
        (mul_le_of_le_one_left (mul_nonneg tp (add_nonneg ((p i).2.1 x) ((p j).2.1 x)))
          (paint_bounds _ _).2))
    (fun i j h => by rw [paint_zero (far_disjoint h),zero_mul])
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one,mul_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat] at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform fifth-power estimate for sums on supports of size one and two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

set_option maxHeartbeats 800000 in
theorem paint_sum {b : ℝ} (p : PosFamily A θ) (bp : 0 ≤ b) (pd : 0 ≤ δ) (cp : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^5*δ ≤ c^5)
    (sz : ∀ i, (S i).card = h) (size : h ≤ 2)
    (variance : ∀ x, ‖x‖ = 1 → (∑ i, A i) x = ‖∑ i, A i‖ • x →
      ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ b*‖∑ i, A i‖)
    (distinct : ∀ i j k l m,
      Disjoint (S i) (S j) → Disjoint (S i) (S k) → Disjoint (S j) (S k) →
      Disjoint (S i) (S l) → Disjoint (S j) (S l) → Disjoint (S k) (S l) →
      Disjoint (S i) (S m) → Disjoint (S j) (S m) → Disjoint (S k) (S m) →
      Disjoint (S l) (S m) → ‖A i * (A j * (A k * (A l * A m)))‖ ≤ δ) :
    ‖∑ i, A i‖ ≤ 10^20*b+100*c := by
  by_contra! hi
  obtain ⟨x,n,e⟩ := p.attain hi (by positivity)
  let u := ‖∑ i, A i‖
  change 10^20*b+100*c < u at hi
  have up : 0 ≤ u := norm_nonneg _
  obtain ⟨f,g⟩ := paint_good A up sz e (variance x n e)
    (by linarith only [hi,cp])
  have lo : u ≤ 25*(paintMean h*u) := by
    have low : (1/5:ℝ)^2 ≤ paintMean h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    linarith only [mul_le_mul_of_nonneg_right low up]
  have bc : paintMean h*u ≤ u := mul_le_of_le_one_left up
    (pow_le_one₀ (by norm_num) (by norm_num))
  have z (a : Fin 5) := p.portion (colorCell S a f)
  have y := fifth_product up n lo bc (z 0) (z 1) (z 2) (z 3) (z 4)
    (g 0) (g 1) (g 2) (g 3) (g 4)
  have l := (paint_product_le f pd distinct).trans fit
  have v : 100*c < u := by linarith only [hi,bp]
  linarith only [y,l,pow_lt_pow_left₀ v (by positivity) (by decide : (5:ℕ) ≠ 0),pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
