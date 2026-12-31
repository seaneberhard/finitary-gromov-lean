/- Growth project. Selecting finitely many letters for a linear test.
   Apache-2.0. -/
module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.Positivity
public import PowerGap.WeightedWords
public import PowerGap.BeyondAverages
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace Growth.SampleBasis
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ V] in
theorem select {J : Type} [Fintype J] (b : Basis J ℝ V) (v : I → V)
    (a : J → I) (h : v ∘ a = b) :
    ∃ f : J → I, ∀ i : I, ∃ c : J → ℝ, (∀ j, |c j| ≤ 1) ∧
      ∑ j, c j • v (f j) = v i := by
  let F (w : J → I) := |b.det (v ∘ w)|
  obtain ⟨f,_,top⟩ := exists_max_image univ F (univ_nonempty_iff.mpr ⟨a⟩)
  have high : 1 ≤ |b.det (v ∘ f)| := by
    have l := top a (mem_univ _)
    simpa only [F,h,b.det_self,abs_one] using l
  have pos := (zero_lt_one.trans_le high)
  have ⟨li,s⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp pos))
  let e := Basis.mk li s.ge
  refine ⟨f,fun i => ⟨fun j => e.repr (v i) j,fun j => ?_,?_⟩⟩
  · have y := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update li s.ge j) (v i)
    change b.det (v ∘ f)* e.repr (v i) j = b.det (Function.update (v ∘ f) j (v i)) at y
    have eq : Function.update (v ∘ f) j (v i) = v ∘ (Function.update f j i) := by
      funext l
      by_cases k : l = j <;> simp [k]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_one,←abs_mul,y,eq]
    exact top _ (mem_univ _)
  · simpa only [e,Basis.coe_mk,Function.comp_apply] using e.sum_repr (v i)
end Growth.SampleBasis
end
@[expose] public noncomputable section
namespace Growth.SampleBasis
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
theorem choose (v : I → V) :
    ∃ (J : Type) (_ : Fintype J) (f : J → I),
      Fintype.card J ≤ finrank ℝ V ∧
        ∀ i : I, ∃ c : J → ℝ, (∀ j, |c j| ≤ 1) ∧
          ∑ j, c j • v (f j) = v i := by
  obtain ⟨J,a,i,s,l⟩ := exists_linearIndependent' ℝ v
  let _ := Fintype.ofInjective a i
  let W := Submodule.span ℝ (Set.range (v ∘ a))
  have mem (i : I) : v i ∈ W := by
    unfold W
    rw [s]
    exact Submodule.subset_span (Set.mem_range_self _)
  let b := Basis.span l
  let y (i : I) : W := ⟨v i,mem i⟩
  have e : y ∘ a = b := by funext j;exact Subtype.ext (Basis.coe_span_apply l j).symm
  obtain ⟨f,h⟩ := select b y a e
  refine ⟨J,_,f,l.fintype_card_le_finrank,fun i => ?_⟩
  obtain ⟨c,r,q⟩ := h i
  refine ⟨c,r,?_⟩
  have u := congrArg W.subtype q
  rw [map_sum] at u
  simp only [map_smul] at u
  exact u
end Growth.SampleBasis
end
@[expose] public noncomputable section
namespace Growth.SampleBasis
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
structure Sample {Γ J : Type} [Group Γ] [Fintype J]
    (X : Finset Γ) (v : Γ → V) (f : J → Γ) : Prop where
  mem : ∀ j, f j ∈ X
  symmetric : ∃ φ : J ≃ J, ∀ j, f (φ j) = (f j)⁻¹
  coeff : ∀ i ∈ X, ∃ (K : Type) (_ : Fintype K) (t : K → J) (c : K → ℝ),
    Fintype.card K ≤ Fintype.card J ∧ (∀ k, |c k| ≤ 1) ∧
    ∑ k, c k • v (f (t k)) = v i

variable {Γ J : Type} [Group Γ] [Fintype J] {X : Finset Γ} {v : Γ → V}
  {f : J → Γ} {D : ℝ}

omit [FiniteDimensional ℝ V] in
theorem Sample.test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Sample X v f) (p : 0 ≤ D) (l : V →ₗ[ℝ] F)
    (h : ∀ j, ‖l (v (f j))‖ ≤ D) (i : Γ) (e : i ∈ X) :
    ‖l (v i)‖ ≤ Fintype.card J * D := by
  obtain ⟨K,w,t,c,k,b,q⟩ := a.coeff i e
  rw [←q,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : K, D := by
      apply sum_le_sum
      intro u _
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (b _)).trans (h _)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) p
end Growth.SampleBasis
end
@[expose] public noncomputable section
namespace Growth.SampleBasis
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {Γ : Type} [Group Γ] {X : Finset Γ}

theorem sample (v : Γ → V) (ne : X.Nonempty) (sym : ∀ x ∈ X, x⁻¹ ∈ X) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (t : K → Γ),
      Fintype.card K ≤ 2*(finrank ℝ V+1) ∧ Sample X v t := by
  obtain ⟨y,y0⟩ := ne
  obtain ⟨J,f,u,b,c⟩ := choose (fun i : X => v i)
  let t : Option J → Γ := fun k => k.elim y (fun j => (u j).val)
  let a (k : Bool × Option J) := if k.1 then (t k.2)⁻¹ else t k.2
  refine ⟨_,_,⟨(false,none)⟩,a,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right b _)
  · rintro ⟨p,k⟩
    have e : t k ∈ X := by
      cases k with
      | none => exact y0
      | some j => exact (u j).property
    cases p
    · exact e
    · exact sym _ e
  · let r : Bool × Option J → Bool × Option J := fun k => (!k.1,k.2)
    have z : Function.Involutive r := by rintro ⟨p,k⟩;cases p <;> rfl
    refine ⟨⟨r,r,z,z⟩,?_⟩
    rintro ⟨p,k⟩
    change a (r (p,k)) = (a (p,k))⁻¹
    cases p <;> simp [a,r]
  intro i hi
  obtain ⟨w,h,u'⟩ := c ⟨i,hi⟩
  refine ⟨J,f,fun j => (false,some j),w,?_,h,u'⟩
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option]
  omega
end Growth.SampleBasis
end


/- Growth project. Centering an affine action by finite energy descent.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.JumpCenters
open BGT.Gap.Power.Rotations
open Module Finset
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

variable {I E : Type} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : I → Rot E} {b : I → E} {φ : I ≃ I} {B ε : ℝ} {z x : E} {n : ℕ}
def shift (M : I → Rot E) (b : I → E) (x : E) (i : I) : E :=
  b i + M i x - x

structure Pairing (M : I → Rot E) (b : I → E) (φ : I ≃ I) : Prop where
  lin : ∀ i, M (φ i) = (M i).symm
  jump : ∀ i, (M i).symm (b i) = -b (φ i)

omit [Fintype I] in
theorem Pairing.shifted (r : Pairing M b φ) (x : E) :
    Pairing M (shift M b x) φ := by
  refine ⟨r.lin,fun i => ?_⟩
  rw [shift,shift,map_sub,map_add,r.lin,r.jump,LinearIsometryEquiv.symm_apply_apply]
  abel

theorem Pairing.tilt (r : Pairing M b φ) (x : E) :
    ∑ i, ⟪b i,M i x-x⟫ = -(2*⟪∑ i, b i,x⟫) := by
  have h (i : I) : ⟪b i,M i x⟫ = -⟪b (φ i),x⟫ := by
    have e := (M i).symm.inner_map_map (b i) (M i x)
    rw [r.jump,inner_neg_left,LinearIsometryEquiv.symm_apply_apply] at e
    exact e.symm
  simp only [inner_sub_right,h,sum_sub_distrib,sum_neg_distrib,sum_inner]
  rw [Equiv.sum_comp φ (fun y => ⟪b y,x⟫)]
  ring

def cost (b : I → E) := ∑ i, ‖b i‖^2

omit [InnerProductSpace ℝ E] in
theorem cost_zero (b : I → E) : 0 ≤ cost b := sum_nonneg fun _ _ => sq_nonneg _

omit [InnerProductSpace ℝ E] in
theorem cost_one (b : I → E) (i : I) : ‖b i‖^2 ≤ cost b :=
  single_le_sum (f := fun j => ‖b j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem Pairing.change (r : Pairing M b φ) (x : E) :
    cost (shift M b x) ≤ cost b + Fintype.card I * (4*‖x‖^2) - 4*⟪∑ i, b i,x⟫ := by
  have h (i : I) : ‖shift M b x i‖^2 ≤ ‖b i‖^2 + 4*‖x‖^2 + 2*⟪b i, M i x - x⟫ := by
    have q := norm_sub_le (M i x) x
    rw [LinearIsometryEquiv.norm_map] at q
    rw [shift,add_sub_assoc,norm_add_sq_real]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) q 2]
  have u := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,r.tilt] at u
  unfold cost
  linarith only [u]
end Growth.JumpCenters
end
@[expose] public noncomputable section
namespace Growth.JumpCenters
open BGT.Gap.Power.Rotations
open Module Finset
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

variable {I E : Type} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : I → Rot E} {b : I → E} {φ : I ≃ I} {B ε : ℝ} {z x : E} {n : ℕ}
theorem step (r : Pairing M b φ) (p : 0 < ε) (e : Fintype.card I * ε < ‖∑ i, b i‖) :
    ∃ x, ‖x‖ = ε/2 ∧ cost (shift M b x) + Fintype.card I * ε^2 ≤ cost b := by
  let y := ∑ i, b i
  have u : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) e
  let x := (ε/(2*‖y‖)) • y
  have l : ‖x‖ = ε/2 := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  have g : ⟪y,x⟫ = ε*‖y‖/2 := by
    unfold x
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have h := r.change x
  change _ ≤ _ - 4*⟪y,x⟫ at h
  rw [g,l] at h
  change _ < ‖y‖ at e
  exact ⟨x,l,by linarith only [h,mul_lt_mul_of_pos_left e p]⟩
end Growth.JumpCenters
end
@[expose] public noncomputable section
namespace Growth.JumpCenters
open BGT.Gap.Power.Rotations
open Module Finset
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

variable {I E : Type} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : I → Rot E} {b : I → E} {φ : I ≃ I} {B ε : ℝ} {z x : E} {n : ℕ}
theorem choose (r : Pairing M b φ) (p : 0 < ε) (price : cost b < n * (Fintype.card I * ε^2)) :
    ∃ x, ‖x‖ ≤ n*(ε/2) ∧ cost (shift M b x) ≤ cost b ∧
       ‖∑ i, shift M b x i‖ ≤ Fintype.card I * ε := by
  by_contra! h
  have aux (m : ℕ) (u : m ≤ n) :
      ∃ x, ‖x‖ ≤ m*(ε/2) ∧ cost (shift M b x) + m * (Fintype.card I * ε^2) ≤ cost b := by
    induction m with
    | zero =>
      refine ⟨0,?_⟩
      have e : shift M b 0 = b := by funext; simp [shift]
      simp [e]
    | succ m ih =>
      obtain ⟨x,k,l⟩ := ih (by omega)
      have a : cost (shift M b x) ≤ cost b :=
        le_trans (le_add_of_nonneg_right (by positivity)) l
      obtain ⟨y,i,j⟩ := step (r.shifted x) p
        (h x (k.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))) a)
      have e : shift M (shift M b x) y = shift M b (x+y) := by
        funext
        simp only [shift,map_add]
        abel
      rw [e] at j
      refine ⟨x+y,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (norm_add_le ..).trans (add_le_add k i.le)
      · rw [Nat.cast_succ]
        linarith only [l,j]
  obtain ⟨x,_,e⟩ := aux n le_rfl
  exact price.not_ge ((le_add_of_nonneg_left (cost_zero _)).trans e)
end Growth.JumpCenters
end

/- Growth project. A scalar potential controlling the stopped affine walk.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringSteps
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
theorem estimate (p : 0 < a) (q : a ≤ 1/2) (l : 0 ≤ L) (sm : |x| ≤ L)
    (j : x ≤ D) (h : 0 ≤ ε) (pos : 0 ≤ D)
    (t s : I → ℝ) (small : |av t| ≤ ε)
    (bound : ∀ i, (x+t i)^2 + L*(x+t i) + s i ≤ 2*L*D+y) :
    x^2 + L*x + (a * av (fun i => t i^2) + (1-a)*av s) ≤
      2*L*D + (1-a)*y + 3*L*ε := by
  have e := av_le (u:=fun i => (x+t i)^2 + L*(x+t i) + s i) bound
  have z : av (fun i => (x+t i)^2 + L*(x+t i) + s i) =
      x^2 + L*x + (2*x+L)* av t + av (fun i => t i^2) + av s := by
    have f (i) : (x+t i)^2 + L*(x+t i) =
        x^2 + L*x + (2*x+L)*t i + t i^2 := by ring
    have ne := (mass (I:=I)).ne'
    simp only [f]
    simp only [av,smul_eq_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,mul_add,
      inv_mul_cancel_left₀ ne]
    ring
  rw [z] at e
  have k : -(3*L*ε) ≤ (2*x+L)*av t :=
    (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul (by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp sm,l])
        small (abs_nonneg _) (by positivity)))).1
  have f : x^2 + L*x ≤ 2*L*D := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr j) (show 0 ≤ L+x by linarith [abs_le.mp sm]),
      mul_le_mul_of_nonneg_left (abs_le.mp sm).2 pos]
  have v : 0 ≤ 1-a := by linarith
  linarith only [mul_le_mul_of_nonneg_left e v,mul_le_mul_of_nonneg_left k v,
    mul_le_mul_of_nonneg_left f p.le, mul_nonneg (by linarith only [q] : 0 ≤ 1-2*a)
      (av_nonneg (fun i => sq_nonneg (t i))),mul_nonneg p.le (mul_nonneg l h)]
end Growth.SteeringSteps
end
@[expose] public noncomputable section
namespace Growth.SteeringSteps
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem mean_shift (b : I → E) (v : E) :
    av (fun i => ⟪v,b i⟫) = ⟪v,av b⟫ := by
  rw [av,av,real_inner_smul_right,inner_sum,smul_eq_mul]

structure Plan (X : Finset (Word G E)) (u : I → Word G E) (C : E →L[ℝ] E)
    (P : Submodule ℝ E) (a g d ε : ℝ) : Prop where
  letter : Alphabet X
  sample : ∀ i, u i ∈ X
  small : ∀ w ∈ X, ‖w • (0:E)‖ ≤ d
  mean : ‖av (fun i => u i • (0:E))‖ ≤ ε
  half : a ≤ 1/2
  data : Data (fun i => lin G E (u i)) (fun i => u i • (0:E)) a g P C

def cur (v : E) (z : Word G E) : E := (lin G E z).symm v
def pos (v : E) (z : Word G E) := ⟪v,z • (0:E)⟫

omit [FiniteDimensional ℝ E] in
theorem cur_mul (v : E) (z u : Word G E) :
    cur v (z*u) = (lin G E u).symm (cur v z) := by
  rw [cur,cur,map_mul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem cur_norm (v : E) (z : Word G E) : ‖cur v z‖ = ‖v‖ :=
  LinearIsometryEquiv.norm_map _ _

omit [FiniteDimensional ℝ E] in
theorem pos_mul (v : E) (z u : Word G E) :
    pos v (z*u) = pos v z + ⟪cur v z,u • (0:E)⟫ := by
  rw [pos,pos,mul_smul,linear z,inner_add_right,add_comm]
  congr 1
  rw [cur,←(lin G E z).inner_map_map ((lin G E z).symm v),LinearIsometryEquiv.apply_symm_apply]

theorem Plan.norm (h : Plan X u C P a g d ε) : ‖C‖ ≤ d^2 :=
  (h.data.fixed.bound h.data.pos h.data.small).trans (cov_size fun i => h.small _ (h.sample i))
end Growth.SteeringSteps
end
@[expose] public noncomputable section
namespace Growth.SteeringSteps
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
theorem Plan.loss (h : Plan X u C P a g d ε) (s : 0 ≤ D) (l : 0 ≤ L)
    (e : 0 ≤ ε) (t : 0 ≤ R) (v : E) (size : ‖v‖ ≤ R)
    (c : R * (n*d) ≤ L) (bad : ∀ w ∈ X^n, pos v w ≤ D)
    (m : ℕ) (len : k+m ≤ n) (y : z ∈ X^k) :
    pos v z ^2 + L*pos v z + quad (cur v z) C ≤
       2*L*D + ((1-a)^m*(d^2*R^2) + m*(3*L*(R*ε))) := by
  have v₀ : ‖cur v z‖ ≤ R := (cur_norm v z).le.trans size
  have s₀ := h.letter.pad y (show k ≤ n by omega)
  have b₀ := bad _ s₀
  have l₀ : |pos v z| ≤ L :=
    (abs_real_inner_le_norm ..).trans ((mul_le_mul size (height h.small s₀)
      (norm_nonneg _) t).trans c)
  induction m generalizing k z with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    have sm := (abs_le.mp l₀).2
    have f : pos v z ^2 + L*pos v z ≤ 2*L*D := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr b₀)
        (show 0 ≤ L+pos v z by linarith only [abs_le.mp l₀]),mul_le_mul_of_nonneg_left sm s]
    exact add_le_add f ((le_abs_self _).trans ((quad_le ..).trans
      (mul_le_mul h.norm (pow_le_pow_left₀ (norm_nonneg _) v₀ 2) (sq_nonneg _) (sq_nonneg _))))
  | succ m ih =>
    have p := h.data.fixed
    rw [expand p,cov_eval,Nat.cast_succ,pow_succ' (1-a) m]
    have k' := estimate (y:=(1-a)^m*(d^2*R^2)+m*(3*L*(R*ε))) h.data.pos h.half l l₀
      b₀ (mul_nonneg t e) s (fun i => ⟪cur v z,u i • (0:E)⟫)
      (fun i => quad ((lin G E (u i)).symm (cur v z)) C)
    have j : |av (fun i => ⟪cur v z,u i • (0:E)⟫)| ≤ R*ε := by
      rw [mean_shift (fun i => u i • (0:E))]
      exact (abs_real_inner_le_norm ..).trans (mul_le_mul v₀ h.mean (norm_nonneg _) t)
    refine le_trans (k' j (fun i => ?_)) ?_
    case refine_2 =>
      have := h.data.pos
      linarith only [show 0 ≤ a*m*(3*L*(R*ε)) by positivity]
    rw [←pos_mul,←cur_mul]
    have w₀ : z*u i ∈ X^(k+1) := by rw [pow_succ];exact mul_mem_mul y (h.sample i)
    exact ih (by omega) w₀ ((cur_norm ..).le.trans size) (h.letter.pad w₀ (by omega))
      (bad _ (h.letter.pad w₀ (by omega))) ((abs_real_inner_le_norm ..).trans
        ((mul_le_mul size (height h.small (h.letter.pad w₀ (show k+1 ≤ n by omega)))
          (norm_nonneg _) t).trans c))
end Growth.SteeringSteps
end
@[expose] public noncomputable section
namespace Growth.SteeringSteps
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open Steering SteeredCount PartialSteer

omit [FiniteDimensional ℝ E] in
theorem walk (h : Alphabet X) : Walk (words X) E := by
  refine ⟨fun n => h.pad (show (1:Word G E) ∈ X^0 by rw [pow_zero];exact Finset.mem_one.mpr rfl)
    (Nat.zero_le n),fun {_ _} => (h.power _).inv _,fun a b => mult a b,iso⟩

theorem Plan.support (h : Plan X u C P a g d ε) (s : 0 ≤ D) (l : 0 ≤ L)
    (e : 0 ≤ ε) (t : 0 ≤ R) (j : 0 ≤ r) (p : 0 ≤ g)
    (c : R * (n*d) ≤ L)
    (price : 2*L*D + ((1-a)^n*(d^2*R^2) + n*(3*L*(R*ε))) < g*r^2)
    (v : E) (size : ‖v‖ ≤ R) (far : ¬ Tube Pᗮ R r v) :
    ∃ w ∈ X^n, D < pos v w := by
  by_contra! bad
  have h₁ := h.loss s l e t v size c bad n (k:=0) (z:=1) (by omega)
    (by rw [pow_zero];exact Finset.mem_one.mpr rfl)
  have cp : cur v (1:Word G E) = v := by rw [cur,map_one];rfl
  have ev : pos v (1:Word G E) = 0 := by rw [pos,one_smul,inner_zero_right]
  rw [cp,ev,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at h₁
  have low : r ≤ ‖P.starProjection v‖ := by
    by_contra! a
    apply far
    refine ⟨Pᗮ.orthogonalProjectionOnto v,(Pᗮ.norm_starProjection_apply_le v).trans size,?_⟩
    change dist v (Pᗮ.starProjection v) ≤ r
    rw [dist_eq_norm,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
    exact a.le
  obtain ⟨B,Bp⟩ := h.data.upper
  exact price.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j low 2) p).trans
    ((Bp.floor v).trans h₁))

theorem Plan.steer (h : Plan X u C P a g d ε) (s : 0 ≤ D) (l : 0 ≤ L)
    (e : 0 ≤ ε) (t : 0 ≤ R) (j : 0 ≤ r) (p : 0 ≤ g)
    (c : R * (n*d) ≤ L) (r₁ : (n*d)^2+1 ≤ 2*D)
    (price : 2*L*D + ((1-a)^n*(d^2*R^2) + n*(3*L*(R*ε))) < g*r^2)
    (room : R^2 < k) (len : n*k ≤ m) : Steer (words X) Pᗮ m R r := by
  have w := walk (h.letter.power n)
  have z : Descent (words (X^n)) Pᗮ R r 1 := by
    apply from_support w (B:=n*d)
    intro v a f
    obtain ⟨g,y,b⟩ := h.support s l e t j p c price v a f
    refine ⟨g,?_,height h.small y,?_⟩
    · change g ∈ (X^n)^1; rwa [pow_one]
    change ((n*d)^2+1)/2 ≤ pos v g
    linarith only [r₁,b]
  intro v a
  have q : ‖v‖^2 < (k:ℝ)*1 := by
    rw [mul_one]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg v) a 2) room
  obtain ⟨g,wg,y⟩ := go w z zero_lt_one k a q
  change g ∈ (X^n)^k at wg
  rw [←pow_mul] at wg
  exact ⟨g,h.letter.pad wg len,y⟩
end Growth.SteeringSteps
end

/- Growth project. A common choice of numerical parameters for the two steering estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringPrices
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
def count (W : ℝ) (i : ℕ) := ⌈W^i⌉₊

theorem edge (p : 1 ≤ W) {j k : ℕ} (h : j ≤ k) : W^j ≤ W^k :=
  pow_le_pow_right₀ p h

theorem step (p : 2 ≤ W) (i : ℕ) : (count W i:ℝ) ≤ W^(i+1) := by
  have u := (by linarith : 1 ≤ W)
  have w := zero_le_one.trans u
  have h := one_le_pow₀ u (n:=i)
  rw [pow_succ,count]
  linarith only [Nat.ceil_lt_add_one (pow_nonneg w i),h,
    mul_le_mul_of_nonneg_left p (pow_nonneg w i)]

theorem log_exp (p : 1 ≤ W) (w : 0 < i) (j : ℕ) (h : (j:ℝ) ≤ W) :
    exp (-(W^(i+1))) ≤ (W^j)⁻¹ := by
  have o := zero_lt_one.trans_le p
  rw [Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  rw [←Real.exp_log (show 0 < W^j by positivity),Real.log_pow,Real.exp_le_exp]
  rw [pow_succ,mul_comm (W^i)]
  exact mul_le_mul h ((Real.log_le_self o.le).trans (le_self_pow₀ p w.ne'))
    (Real.log_nonneg p) o.le

theorem tail (p : 30000 ≤ W) :
    (1-(W^1200)⁻¹)^(count W 1400) ≤ (W^30000)⁻¹ := by
  have u := (by linarith : 1 ≤ W)
  have w := zero_lt_one.trans_le u
  have hp : (W^1200)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ u)
  have a := Real.add_one_le_exp (-(W^1200)⁻¹)
  rw [add_comm,←sub_eq_add_neg] at a
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp) a (count W 1400)).trans ?_
  rw [←Real.exp_nat_mul,mul_neg]
  apply le_trans _ (log_exp u (by decide : 0 < 199) 30000 (by simpa using p))
  rw [Real.exp_le_exp,neg_le_neg_iff,←div_eq_mul_inv,le_div_iff₀ (by positivity),←pow_add]
  exact Nat.le_ceil _

theorem trim (p : 30000 ≤ W) : (W^1200)⁻¹ ≤ 1/2 := by
  have u := (by linarith : 1 ≤ W)
  have l := zero_lt_one.trans_le u
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ W by linarith).trans (le_self_pow₀ u (by decide)))
end Growth.SteeringPrices
end
@[expose] public noncomputable section
namespace Growth.SteeringPrices
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
theorem height (p : 30000 ≤ W) :
    (count W 1400:ℝ) * W^6 ≤ W^1410 := by
  have l : 2 ≤ W := by linarith
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  apply (mul_le_mul_of_nonneg_right (step l _) (by positivity : 0 ≤ W^6)).trans
  rw [←pow_add]
  exact edge w (by decide)

theorem distance (p : 30000 ≤ W) (s : R ≤ W^10300) :
    R*((count W 1400:ℝ) * W^6) ≤ W^11900 ∧
      ((count W 1400:ℝ)*W^6)^2+1 ≤ 2*W^3100 := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  constructor
  · apply (mul_le_mul s (height p) (by positivity) (by positivity)).trans
    rw [←pow_add]
    exact edge w (by decide)
  rw [two_mul]
  apply add_le_add _ (one_le_pow₀ w)
  apply (pow_le_pow_left₀ (by positivity) (height p) _).trans
  rw [←pow_mul]
  exact edge w (by decide)

theorem terminal (p : 30000 ≤ W) (s : R ≤ W^10300) (t : 0 ≤ R) :
    (1-(W^1200)⁻¹)^(count W 1400)*((W^6)^2*R^2) ≤ 1 ∧
    (count W 1400:ℝ)*(3*W^11900*(R*(W^30000)⁻¹)) ≤ 1 := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  have u : 2 ≤ W := by linarith
  constructor
  · apply (mul_le_mul (tail p) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ t s 2) (by positivity)) (by positivity) (by positivity)).trans
    rw [inv_mul_le_iff₀ (by positivity),mul_one,←pow_mul,←pow_mul,←pow_add]
    exact edge w (by decide)
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←div_eq_mul_inv,div_le_one (by positivity)]
  apply (mul_le_mul (mul_le_mul (mul_le_mul (step u 1400)
    (show 3 ≤ W^1 by rw [pow_one];linarith) (by norm_num) (by positivity))
    le_rfl (by positivity) (by positivity)) s t (by positivity)).trans
  rw [←pow_add,←pow_add,←pow_add]
  exact edge w (by decide)
end Growth.SteeringPrices
end
@[expose] public noncomputable section
namespace Growth.SteeringPrices
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
theorem price (p : 30000 ≤ W) (s : R ≤ W^10300) (t : 0 ≤ R) (u : W^7900 ≤ r) :
    2*W^11900*W^3100 + ((1-(W^1200)⁻¹)^(count W 1400)*((W^6)^2*R^2) +
       (count W 1400:ℝ)*(3*W^11900*(R*(W^30000)⁻¹))) < (W^100)⁻¹*r^2 := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  have h : 4*W^15000 < (W^100)⁻¹*r^2 := by
    rw [lt_inv_mul_iff₀ (by positivity),←mul_assoc,mul_comm (W^100),mul_assoc,←pow_add]
    have e : 4*W^(100+15000) < W^1*W^(100+15000) :=
      mul_lt_mul_of_pos_right (by rw [pow_one];linarith only [p]) (by positivity)
    apply e.trans_le
    rw [←pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) u 2)
    rw [←pow_mul]
    exact edge w (by decide)
  rw [mul_assoc,←pow_add]
  obtain ⟨e,f⟩ := terminal p s t
  linarith only [h,e,f,one_le_pow₀ w (n:=15000)]

theorem steer (p : 30000 ≤ W) (s : R ≤ W^10300) (t : 0 ≤ R) (l : W^7900 ≤ r)
    (h : Plan X u C P (W^1200)⁻¹ (W^100)⁻¹ (W^6) (W^30000)⁻¹) :
    Steer (words X) Pᗮ (count W 23000) R r := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  have l₀ : 2 ≤ W := by linarith
  obtain ⟨c,e⟩ := distance p s
  apply h.steer (by positivity) (by positivity) (by positivity) t
    ((show 0 ≤ W^7900 by positivity).trans l) (by positivity) c e (price p s t l)
    (k:=count W 20700)
  · apply lt_of_le_of_lt (pow_le_pow_left₀ t s 2)
    rw [←pow_mul]
    exact (pow_lt_pow_right₀ (show 1 < W by linarith) (by decide : 10300*2 < 20700)).trans_le
      (Nat.le_ceil _)
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  rw [Nat.cast_mul]
  apply (mul_le_mul (step l₀ 1400) (step l₀ 20700) (by positivity) (by positivity)).trans
  rw [←pow_add]
  exact (edge w (by decide : 1400+1+(20700+1) ≤ 23000)).trans (Nat.le_ceil _)
end Growth.SteeringPrices
end
@[expose] public noncomputable section
namespace Growth.SteeringPrices
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
theorem jump_bound (p : 30000 ≤ W) (e : (finrank ℝ E:ℝ) ≤ W)
    (c : (Fintype.card I:ℝ) ≤ W)
    (h : Data M b (W^1200)⁻¹ (W^100)⁻¹ P C) (i : I) :
    ‖Pᗮ.starProjection (b i)‖ ≤ (W^45)⁻¹ := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  apply le_of_sq_le_sq _ (by positivity)
  apply (h.jumps i).trans
  apply le_trans (b:=W*(W^2*(W^100)⁻¹))
  · gcongr
  rw [←mul_assoc,←div_eq_mul_inv,inv_pow,←pow_mul,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_succ',←pow_add]
  exact edge w (by decide)

theorem spin_bound [Nontrivial E] (p : 30000 ≤ W) (e : (finrank ℝ E:ℝ) ≤ W)
    (c : (Fintype.card I:ℝ) ≤ W) (l : ∀ i, ‖b i‖ ≤ W^6)
    (h : Data M b (W^1200)⁻¹ (W^100)⁻¹ P C) (i : I) :
    commError P.starProjection (M i) ≤ (W^450)⁻¹ := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  apply le_of_sq_le_sq _ (by positivity)
  apply (h.stays l i).trans
  rw [inv_inv]
  apply le_trans (b:=(W^2*W^100)^2*(W*(W*W*(W^1200)⁻¹*((W^6)^2)^2)))
  · have f : 4 ≤ W := by linarith
    gcongr
  have a : (W^2*W^100)^2*(W*(W*W*(W^1200)⁻¹*((W^6)^2)^2)) =
      W^231*(W^1200)⁻¹ := by ring
  rw [a,←div_eq_mul_inv,inv_pow,←pow_mul,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_add]
  exact edge w (by decide)

structure Output (X : Finset (Word G E)) (f : I → Word G E) (P : Submodule ℝ E)
    (W : ℝ) : Prop where
  jumps : ∀ i, ‖Pᗮ.starProjection (f i • (0:E))‖ ≤ (W^45)⁻¹
  comm : ∀ i, commError P.starProjection (lin G E (f i)) ≤ (W^450)⁻¹
  move : ∀ R r, 0 ≤ R → R ≤ W^10300 → W^7900 ≤ r →
    Steer (words X) Pᗮ (count W 23000) R r

theorem get (p : 30000 ≤ W) (e : (finrank ℝ E:ℝ) ≤ W)
    (c : (Fintype.card I:ℝ) ≤ W)
    (l : Alphabet X) (s : ∀ i, u i ∈ X) (b : ∀ w ∈ X, ‖w • (0:E)‖ ≤ W^6)
    (v : ‖av (fun i => u i • (0:E))‖ ≤ (W^30000)⁻¹) :
    ∃ P, Output X u P W := by
  have w : 1 ≤ W := by linarith
  have := zero_lt_one.trans_le w
  obtain ⟨P,C,f⟩ := data (fun i => lin G E (u i)) (fun i => u i • (0:E))
    (by positivity : 0 < (W^1200)⁻¹) (inv_le_one_of_one_le₀ (one_le_pow₀ w))
    (by positivity : 0 < (W^100)⁻¹) (inv_le_one_of_one_le₀ (one_le_pow₀ w))
  refine ⟨P,jump_bound p e c f,?_,fun R r t a z => steer p a t z ⟨l,s,b,v,trim p,f⟩⟩
  cases subsingleton_or_nontrivial E with
  | inr j => exact spin_bound p e c (fun i => b _ (s i)) f
  | inl j =>
    intro i
    rw [commError,Subsingleton.elim (P.starProjection*_) (op _ * P.starProjection),
      sub_self,norm_zero]
    positivity
end Growth.SteeringPrices
end

/- Growth project. Choose a common centre and control all linear tests by the selected jumps.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MovingCenter
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
def Cocycle (U : Γ →* Rot E) (b : Γ → E) := ∀ i j, b (i*j) = U i (b j) + b i
def atPoint (U : Γ →* Rot E) (b : Γ → E) (x : E) (i : Γ) := b i + U i x - x

omit [FiniteDimensional ℝ E] in
theorem Cocycle.zero (u : Cocycle U b₀) : b₀ 1 = 0 := by
  have e := u 1 1
  rw [one_mul,map_one,lin_one] at e
  exact (add_left_cancel (by simpa only [add_zero] using e : b₀ 1+0 = b₀ 1+b₀ 1)).symm

omit [FiniteDimensional ℝ E] in
theorem Cocycle.inv (u : Cocycle U b₀) (z) : (U z).symm (b₀ z) = -b₀ z⁻¹ := by
  have e := u z⁻¹ z
  rw [inv_mul_cancel,u.zero,map_inv] at e
  exact eq_neg_of_add_eq_zero_left e.symm

omit [FiniteDimensional ℝ E] in
theorem Cocycle.at_center (u : Cocycle U b₀) (x : E) : Cocycle U (atPoint U b₀ x) := by
  intro i j
  simp only [atPoint,u i j,map_mul,lin_mul,map_add,map_sub]
  abel

abbrev Pair (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (E →L[ℝ] E) × E

def coeff (U : Γ →* Rot E) (b : Γ → E) (i : Γ) : Pair E :=
  (op (U i) - 1,b i)

theorem pair_rank (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    finrank ℝ (Pair E) = finrank ℝ E ^ 2 + finrank ℝ E := by
  rw [finrank_prod,← (LinearMap.toContinuousLinearMap :
    (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,finrank_linearMap,sq]

def test (x : E) (A : E →L[ℝ] E) : Pair E →ₗ[ℝ] E where
  toFun p := A (p.2+p.1 x)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,add_apply,map_add]
    abel
  map_smul' c p := by
    change A (c • p.2 + c • p.1 x) = c • A (p.2+p.1 x)
    rw [←smul_add,map_smul]

omit [FiniteDimensional ℝ E] in
theorem tested (U : Γ →* Rot E) (b : Γ → E) (i : Γ) (A : E →L[ℝ] E) (x : E) :
    test x A (coeff U b i) = A (atPoint U b x i) := by
  change A (b i + (op (U i) - 1) x) = _
  rw [sub_apply,one_apply_eq_self,←add_sub_assoc]
  rfl

def derive (A : E →L[ℝ] E) : Pair E →ₗ[ℝ] E →L[ℝ] E where
  toFun p := A*p.1-p.1*A
  map_add' p q := by simp only [Prod.fst_add,mul_add,add_mul,add_sub_add_comm]
  map_smul' c p := by
    change A*(c • p.1)-(c • p.1)*A = c • (A*p.1-p.1*A)
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]

omit [FiniteDimensional ℝ E] in
theorem derived (U : Γ →* Rot E) (b : Γ → E) (i : Γ) (A : E →L[ℝ] E) :
    ‖derive A (coeff U b i)‖ = commError A (U i) := by
  change ‖A*(op (U i)-1)-(op (U i)-1)*A‖ = _
  rw [mul_sub,sub_mul,mul_one,one_mul,sub_sub_sub_cancel_right]
  rfl
end Growth.MovingCenter
end
@[expose] public noncomputable section
namespace Growth.MovingCenter
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
structure BasisControl (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E) (f : I → Γ)
    (K : ℝ) : Prop where
  count : (Fintype.card I:ℝ) ≤ K
  mem : ∀ i, f i ∈ F
  moves : ∀ (A : E →L[ℝ] E) {d : ℝ}, 0 ≤ d → (∀ i, ‖A (b (f i))‖ ≤ d) →
    ∀ g ∈ F, ‖A (b g)‖ ≤ K*d
  comm : ∀ (A : E →L[ℝ] E) {d : ℝ}, 0 ≤ d → (∀ i, commError A (U (f i)) ≤ d) →
    ∀ g ∈ F, commError A (U g) ≤ K*d

omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem control (s : Sample F (coeff U b₀) f) (c : (Fintype.card I:ℝ) ≤ K) (x : E) :
    BasisControl F U (atPoint U b₀ x) f K := by
  refine ⟨c,s.mem,?_,?_⟩
  · intro A d p h g e
    have y := s.test p (test x A) (fun i => by rw [tested];exact h i) g e
    rw [tested] at y
    exact y.trans (mul_le_mul_of_nonneg_right c p)
  intro A d p h g e
  have y := s.test p (derive A) (fun i => by rw [derived];exact h i) g e
  rw [derived] at y
  exact y.trans (mul_le_mul_of_nonneg_right c p)

omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem pairing (s : Sample F (coeff U b₀) f) (u : Cocycle U b₀) :
    ∃ φ, Pairing (fun i => U (f i)) (fun i => b₀ (f i)) φ := by
  obtain ⟨φ,w⟩ := s.symmetric
  refine ⟨φ,fun i => ?_,fun i => ?_⟩
  · rw [w,map_inv];rfl
  rw [w,u.inv]
end Growth.MovingCenter
end
@[expose] public noncomputable section
namespace Growth.MovingCenter
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
structure Centered (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E) (f : I → Γ)
    (K W : ℝ) : Prop extends BasisControl F U b f K where
  law : Cocycle U b
  bound : ∀ g ∈ F, ‖b g‖ ≤ K^3
  small : ‖av (fun i => b (f i))‖ ≤ (W^30000)⁻¹

omit [FiniteDimensional ℝ E] in
theorem adapted (s : Sample F (coeff U b₀) f) (u : Cocycle U b₀)
    (c : (Fintype.card I:ℝ) ≤ K) (w : K ≤ W) (p : 30000 ≤ W)
    (q : 1 ≤ K) (l : ∀ g ∈ F, ‖b₀ g‖ ≤ K) :
    ∃ z, ‖z‖ ≤ W^30020 ∧ Centered F U (atPoint U b₀ z) f K W := by
  obtain ⟨φ,a⟩ := pairing s u
  have w₀ : 1 < W := by linarith
  have w₁ : 2 ≤ W := by linarith
  have k₀ := zero_lt_one.trans_le q
  have w₂ := k₀.trans_le w
  have r : cost (fun i => b₀ (f i)) ≤ (Fintype.card I:ℝ)*K^2 := by
    simpa only [JumpCenters.cost,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (l _ (s.mem i)) 2
  have e : K^2 < count W 60010 * (((W^30000)⁻¹)^2) := by
    rw [inv_pow,←div_eq_mul_inv,lt_div_iff₀ (by positivity)]
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k₀.le w 2)
      (show 0 ≤ (W^30000)^2 by positivity))
    rw [←pow_mul,←pow_add]
    exact pow_lt_pow_right₀ w₀ (by decide)
  have h := mul_lt_mul_of_pos_left e (RotationMean.mass (I:=I))
  rw [mul_left_comm _ (count W 60010:ℝ)] at h
  obtain ⟨z,m,y,g⟩ := JumpCenters.choose a (by positivity) (r.trans_lt h)
  have b : ‖z‖ ≤ W^30020 := by
    apply m.trans
    apply le_trans (b:=(W^(60010+1))*(W^30000)⁻¹)
    · exact mul_le_mul (step w₁ _) (half_le_self (by positivity)) (by positivity) (by positivity)
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),←pow_add]
    exact edge w₀.le (by decide)
  have t := control s c z
  refine ⟨z,b,t,u.at_center z,?_,?_⟩
  · intro g₁ e₁
    have d (i : I) : ‖atPoint U b₀ z (f i)‖ ≤ K^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (cost_one _ i).trans (y.trans (r.trans ?_))
      rw [←pow_mul]
      exact (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans (by
        rw [←pow_succ']; exact edge q (by decide))
    have h₀ := t.moves 1 (sq_nonneg K) (fun i => d i) g₁ e₁
    rwa [one_apply_eq_self,←pow_succ'] at h₀
  rw [av,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ RotationMean.mass]
  exact g

theorem choose (l : Alphabet F) (u : Cocycle U b₀) (w : K ≤ W) (p : 30000 ≤ W)
    (q : 1 ≤ K) (c : 2*((finrank ℝ E:ℝ)^2+finrank ℝ E+1) ≤ K)
    (y : ∀ g ∈ F, ‖b₀ g‖ ≤ K) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → Γ) (z : E),
      ‖z‖ ≤ W^30020 ∧ Centered F U (atPoint U b₀ z) f K W := by
  obtain ⟨I,i,e,f,j,s⟩ := SampleBasis.sample (coeff U b₀)
    (show F.Nonempty from ⟨1,by simpa using l.pad (show (1:Γ) ∈ F^0 by
      rw [pow_zero];exact Finset.mem_one.mpr rfl) (by decide : 0 ≤ 1)⟩) l.inv
  rw [pair_rank] at j
  refine ⟨I,i,e,f,adapted s u (le_trans ?_ c) w p q y⟩
  exact_mod_cast j
end Growth.MovingCenter
end

/- Growth project. Lifting a centered affine alphabet to a compressed action.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
def entry (J : H →ₗᵢ[ℝ] E) (b : Γ → E) (V : Γ → Rot H) (g : Γ) : Word Γ H :=
  LabelledMotion.lift g (V g) (down J (b g))

def set (F : Finset Γ) (J : H →ₗᵢ[ℝ] E) (b : Γ → E) (V : Γ → Rot H) :=
  insert (1:Word Γ H) (F.image (entry J b V) ∪ (F.image (entry J b V))⁻¹)

theorem membership :
    w₀ ∈ set F J b₀ V ↔ w₀ = 1 ∨ (∃ x ∈ F, entry J b₀ V x = w₀) ∨
      (∃ x ∈ F, (entry J b₀ V x)⁻¹ = w₀) := by
  simp only [set,mem_insert,mem_union,Finset.mem_inv,mem_image]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
    exact ⟨x,hx,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨_,⟨x,hx,rfl⟩,e⟩

theorem alphabet (F : Finset Γ) (J : H →ₗᵢ[ℝ] E) (b : Γ → E) (V : Γ → Rot H) :
    Alphabet (set F J b V) := by
  refine ⟨mem_insert_self ..,fun w e => ?_⟩
  rw [membership] at e ⊢
  rcases e with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · simp
  · exact .inr (.inr ⟨_,hx,rfl⟩)
  rw [inv_inv]
  exact .inr (.inl ⟨_,hx,rfl⟩)

theorem entry_zero (J : H →ₗᵢ[ℝ] E) (b : Γ → E) (V : Γ → Rot H) (g : Γ) :
    entry J b V g • (0:H) = down J (b g) := by
  rw [entry,act_lift,map_zero,add_zero]

omit [FiniteDimensional ℝ H] in
theorem inv_zero (w : Word Γ H) :
    w⁻¹ • (0:H) = -(lin Γ H w).symm (w • (0:H)) := by
  have j := linear w⁻¹ (w • (0:H))
  rw [inv_smul_smul,map_inv] at j
  exact eq_neg_of_add_eq_zero_right j.symm

structure Letter (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (J : H →ₗᵢ[ℝ] E) (δ d : ℝ) (w : Word Γ H) : Prop where
  label : lab Γ H w ∈ F
  size : ‖w • (0:H)‖ ≤ d
  lin : Shadows J (U (lab Γ H w)) (LabelledMotion.lin Γ H w) δ
  move : ‖down J (b (lab Γ H w))-w • (0:H)‖ ≤ δ*d
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
theorem letters (h : Alphabet F) (u : Cocycle U b₀) (p : 0 ≤ δ) (t : 0 ≤ d)
    (q : ∀ x ∈ F, ‖b₀ x‖ ≤ d) (s : ∀ x ∈ F, Shadows J (U x) (V x) δ)
    (a : w₀ ∈ set F J b₀ V) : Letter F U b₀ J δ d w₀ := by
  rcases membership.mp a with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · refine ⟨by rw [map_one];exact h.unit,by simpa using t,?_,?_⟩
    · rw [map_one,map_one,map_one]
      intro y
      rw [lin_one,lin_one,sub_self,norm_zero]
      positivity
    rw [map_one,u.zero,map_zero,one_smul,sub_self,norm_zero]
    positivity
  · refine ⟨hx,?_,?_,?_⟩
    · rw [entry_zero]
      exact (Rotations.down_le ..).trans (q x hx)
    · rw [entry,lift_lab,lift_lin]
      exact s _ hx
    rw [entry_zero,entry,lift_lab,sub_self,norm_zero]
    positivity
  refine ⟨by rw [map_inv,entry,lift_lab];exact h.inv _ hx,?_,?_,?_⟩
  · rw [LabelledMotion.neg,entry_zero]
    exact (Rotations.down_le ..).trans (q _ hx)
  · rw [map_inv,map_inv,map_inv,entry,lift_lab,lift_lin]
    exact (s _ hx).symm
  rw [inv_zero,map_inv,entry_zero,entry,lift_lab,lift_lin,
    show b₀ x⁻¹ = -(U x).symm (b₀ x) by rw [u.inv,neg_neg]]
  have y := (s x hx).symm.project p (b₀ x)
  simpa only [map_neg,neg_sub_neg,norm_sub_rev] using y.trans
    (mul_le_mul_of_nonneg_left (q _ hx) p)

omit [FiniteDimensional ℝ E] in
theorem amount (u : Cocycle U b₀) (q : ∀ x ∈ F, ‖b₀ x‖ ≤ d)
    (h : g₀ ∈ F^n) : ‖b₀ g₀‖ ≤ n*d := by
  induction n generalizing g₀ with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    rw [h,u.zero,norm_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h
    rw [u x y,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le ..).trans (add_le_add ((LinearIsometryEquiv.norm_map ..).le.trans
      (ih hy)) (q _ hx))
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
structure Follows (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (J : H →ₗᵢ[ℝ] E) (δ d : ℝ) (n : ℕ) (w : Word Γ H) : Prop where
  label : lab Γ H w ∈ F^n
  rotation : Shadows J (U (lab Γ H w)) (lin Γ H w) (n*δ)
  error : ‖down J (b (lab Γ H w)) - w • (0:H)‖ ≤ (n:ℝ)^2*δ*d

theorem follows (u : Cocycle U b₀) (p : 0 ≤ δ) (t : 0 ≤ d)
    (q : ∀ x ∈ F, ‖b₀ x‖ ≤ d) (h : ∀ w ∈ Y, Letter F U b₀ J δ d w)
    (v : w₀ ∈ Y^n) : Follows F U b₀ J δ d n w₀ := by
  induction n generalizing w₀ with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    subst w₀
    refine ⟨by rw [map_one,pow_zero];exact Finset.mem_one.mpr rfl,?_,?_⟩
    · rw [map_one,map_one,map_one]
      intro y
      rw [lin_one,lin_one,sub_self,norm_zero]
      positivity
    rw [map_one,u.zero,map_zero,one_smul,sub_self,norm_zero]
    positivity
  | succ n ih =>
    rw [pow_succ'] at v
    obtain ⟨g,r,z,a,rfl⟩ := mem_mul.mp v
    have s := h _ r
    have y := ih a
    refine ⟨by rw [map_mul,pow_succ']; exact mul_mem_mul s.label y.label,?_,?_⟩
    · rw [map_mul,map_mul,map_mul,Nat.cast_succ,add_mul,one_mul]
      exact s.lin.mul y.rotation
    have m := (s.lin.project p (b₀ (lab Γ H z))).trans (mul_le_mul_of_nonneg_left
      (amount u q y.label) p)
    have v₀ := y.error
    rw [← (lin Γ H g).norm_map,map_sub] at v₀
    rw [map_mul,u _ _,map_add,mul_smul,linear g,add_sub_add_comm]
    apply (norm_add_le ..).trans
    refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) s.move).trans
      ((add_le_add (add_le_add m v₀) le_rfl).trans ?_)
    rw [Nat.cast_succ]
    linarith only [show 0 ≤ (n:ℝ)*δ*d by positivity]
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
theorem agree (a : Follows F U b₀ J δ d n w₀) (e : Follows F U b₀ J δ d n w₁)
    (p : 0 ≤ δ) (u : ‖op (U (lab Γ H w₀))-op (U (lab Γ H w₁))‖ ≤ x)
    (v : ‖b₀ (lab Γ H w₀)-b₀ (lab Γ H w₁)‖ ≤ y)
    (z : H) (l : ‖z‖ ≤ R) :
    dist (w₀ • z) (w₁ • z) ≤ (2*(n*δ)+x)*R+(2*((n:ℝ)^2*δ*d)+y) := by
  have yp := (norm_nonneg _).trans u
  have t : ‖U (lab Γ H w₀) (J z) - U (lab Γ H w₁) (J z)‖ ≤ x*‖z‖ :=
    ((op (U (lab Γ H w₀))-op (U (lab Γ H w₁))).le_opNorm (J z)).trans
      (mul_le_mul u (J.norm_map _).le (norm_nonneg _) yp)
  have r := a.rotation z
  rw [norm_sub_rev] at r
  have s : ‖lin Γ H w₀ z -lin Γ H w₁ z‖ ≤ (2*(n*δ)+x)*R := by
    rw [←J.norm_map,map_sub]
    have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add r
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add t (e.rotation z))))
    apply h.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(n*δ)+x))
    exact le_of_eq (by ring)
  have b : ‖w₀ • (0:H)-w₁ • (0:H)‖ ≤ 2*((n:ℝ)^2*δ*d)+y := by
    have m := a.error
    rw [norm_sub_rev] at m
    have t₀ := (Rotations.down_le J _).trans v
    rw [map_sub] at t₀
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    exact (add_le_add m ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add t₀ e.error))).trans_eq (by ring)
  rw [dist_eq_norm,linear w₀ z,linear w₁ z,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add s b)
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
def close (W : ℝ) := (W^100000)⁻¹

structure Input (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (J : H →ₗᵢ[ℝ] E) (V : Γ → Rot H) (W K : ℝ) : Prop where
  letter : Alphabet F
  moves : ∀ x ∈ F, Shadows J (U x) (V x) (close W)
  large : 30000 ≤ W
  one : 1 ≤ K
  rank : (finrank ℝ H:ℝ) ≤ W
  limit : K ≤ W
  small : ∀ x ∈ F, ‖b x‖ ≤ K^3
  law : Cocycle U b

theorem Input.lifted (h : Input F U b₀ J V W K) (v : w₀ ∈ set F J b₀ V) :
    Letter F U b₀ J (close W) (K^3) w₀ := by
  have w := zero_lt_one.trans_le h.one
  have := w.trans_le h.limit
  exact letters h.letter h.law (by unfold close;positivity) (by positivity)
    h.small h.moves v

theorem Input.follows (h : Input F U b₀ J V W K) (v : w₀ ∈ (set F J b₀ V)^n) :
    Follows F U b₀ J (close W) (K^3) n w₀ := by
  have w := zero_lt_one.trans_le h.one
  have := w.trans_le h.limit
  exact AffineTracking.follows h.law (by unfold close;positivity) (by positivity)
    h.small (fun _ => h.lifted) v

theorem Input.label (h : Input F U b₀ J V W K) :
    (set F J b₀ V).image (lab Γ H) = F := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨w,a,rfl⟩
    exact (h.lifted a).label
  intro a
  exact ⟨_,membership.mpr (.inr (.inl ⟨_,a,rfl⟩)),rfl⟩

structure Active (F : Finset Γ) (U : Γ →* Rot E) (b : Γ → E)
    (J : H →ₗᵢ[ℝ] E) (V : Γ → Rot H) (W : ℝ) (Q : Submodule ℝ H) : Prop where
  move : ∀ y ∈ F, ‖liftOp J Qᗮ.starProjection (b y)‖ ≤ (W^44)⁻¹
  comm : ∀ y ∈ F, commError (liftOp J Q.starProjection) (U y) ≤ (W^440)⁻¹
  steer : ∀ R r, 0 ≤ R → R ≤ W^10300 → W^7900 ≤ r →
    Steer (words (set F J b V)) Qᗮ (count W 23000) R r

theorem Input.output (h : Input F U b₀ J V W K)
    (c : Centered F U b₀ f K W) :
    ∃ Q, Output (set F J b₀ V) (fun i => entry J b₀ V (f i)) Q W := by
  refine SteeringPrices.get h.large h.rank (c.count.trans h.limit)
    (alphabet ..) (fun i => membership.mpr (.inr (.inl ⟨_,c.mem i,rfl⟩))) ?_ ?_
  · intro w y
    exact (h.lifted y).size.trans ((pow_le_pow_left₀ (zero_le_one.trans h.one)
      h.limit 3).trans (edge (h.one.trans h.limit) (by decide)))
  have s := (Rotations.down_le J _).trans c.small
  simp only [entry_zero,av,map_smul,map_sum] at s ⊢
  exact s
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
theorem Input.active (h : Input F U b₀ J V W K) (c : Centered F U b₀ f K W) :
    ∃ Q, Active F U b₀ J V W Q := by
  have o := h.one.trans h.limit
  have t : 3 ≤ W := (by norm_num : (3:ℝ) ≤ 30000).trans h.large
  have := zero_lt_one.trans_le o
  obtain ⟨Q,e⟩ := h.output c
  refine ⟨Q,?_,?_,e.move⟩
  · intro g a
    have r := c.moves (liftOp J Qᗮ.starProjection) (by positivity : 0 ≤ (W^45)⁻¹)
      (fun i => by rw [lift_apply,J.norm_map];simpa only [entry_zero] using e.jumps i) g a
    apply r.trans
    rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right h.limit (by positivity)).trans_eq (by rw [←pow_succ'])
  intro g a
  have d : close W ≤ (W^450)⁻¹ := by
    unfold close
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (edge o (by decide))
  have v (i : I) : commError (liftOp J Q.starProjection) (U (f i)) ≤ 3*(W^450)⁻¹ := by
    have r : commError Q.starProjection (V (f i)) ≤ (W^450)⁻¹ := by
      simpa only [entry,lift_lin] using e.comm i
    exact ((h.moves _ (c.mem i)).commutator (by unfold close;positivity)
      Q.starProjection_norm_le r).trans (by linarith only [d])
  apply (c.comm _ (by positivity) v g a).trans
  rw [←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h.limit t (by norm_num) (by positivity))
    (by positivity)).trans
  rw [←sq,←pow_add]
  exact edge o (by decide)
end Growth.AffineTracking
end
@[expose] public noncomputable section
namespace Growth.AffineTracking
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
theorem Input.agreement (h : Input F U b₀ J V W K)
    (m : (n:ℝ) ≤ W^25000) (u : w₀ ∈ (set F J b₀ V)^n)
    (v : w₁ ∈ (set F J b₀ V)^n)
    (e : ‖op (U (lab Γ H w₀))-op (U (lab Γ H w₁))‖ ≤ close W)
    (t : ‖b₀ (lab Γ H w₀)-b₀ (lab Γ H w₁)‖ ≤ close W)
    (z : H) (l : ‖z‖ ≤ W^10300) :
    dist (w₀ • z) (w₁ • z) ≤ 1/2 := by
  have o := h.one.trans h.limit
  have k := zero_lt_one.trans_le h.one
  have w := zero_lt_one.trans_le o
  have b : 12 ≤ W := (by norm_num : (12:ℝ) ≤ 30000).trans h.large
  have e₀ : 0 ≤ close W := by unfold close;positivity
  apply (agree (h.follows u) (h.follows v) e₀ e t z l).trans
  have d : 1 ≤ W^25000 := one_le_pow₀ o
  have s : (n:ℝ)^2*K^3 ≤ W^50003 := by
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) m 2)
      (pow_le_pow_left₀ k.le h.limit 3) (by positivity) (by positivity)).trans
    rw [←pow_mul,←pow_add]
  have p₀ : (2*((n:ℝ)*close W)+close W)*W^10300 ≤ 3*W^50003*close W := by
    calc
      _ ≤ (3*W^25000*close W)*W^10300 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right m e₀,mul_le_mul_of_nonneg_right d e₀]
      _ = 3*(W^25000 * W^10300)*close W := by ring
      _ ≤ _ := by
        rw [←pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (edge o (by decide))
          (by norm_num)) e₀
  have p₁ : 6*W^50003*close W ≤ 1/2 := by
    rw [close,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ = 12 * W^50003 := by ring
      _ ≤ W * W^50003 := mul_le_mul_of_nonneg_right b (by positivity)
      _ ≤ W^100000 := by rw [←pow_succ'];exact edge o (by decide)
  linarith only [p₀,p₁,mul_le_mul_of_nonneg_right s e₀,
    mul_le_mul_of_nonneg_right (one_le_pow₀ o (n:=50003)) e₀]
end Growth.AffineTracking
end

/- Growth project. Grid counts for a tube.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.GridCode
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type} [Fintype J] {v : I → V} {f : J → I}
  {e : Basis J ℝ V} {q : ℕ} {x y : I → Fin q} {L : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
open scoped RealInnerProductSpace
omit [FiniteDimensional ℝ V] in
theorem select {J : Type} [Fintype J] (b : Basis J ℝ V) (v : I → V)
    (a : J → I) (h : v ∘ a = b) :
    ∃ (f : J → I) (e : Basis J ℝ V), v ∘ f = e ∧ ∀ i : I, ∀ j, |e.repr (v i) j| ≤ 1 := by
  let F (w : J → I) := |b.det (v ∘ w)|
  obtain ⟨f,_,top⟩ := exists_max_image univ F (univ_nonempty_iff.mpr ⟨a⟩)
  have high : 1 ≤ |b.det (v ∘ f)| := by
    have l := top a (mem_univ _)
    simpa only [F,h,b.det_self,abs_one] using l
  have pos := (zero_lt_one.trans_le high)
  have ⟨li,s⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp pos))
  let e := Basis.mk li s.ge
  refine ⟨f,e,(Basis.coe_mk _ _).symm,fun i j => ?_⟩
  · have y := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update li s.ge j) (v i)
    change b.det (v ∘ f)* e.repr (v i) j = b.det (Function.update (v ∘ f) j (v i)) at y
    have eq : Function.update (v ∘ f) j (v i) = v ∘ (Function.update f j i) := by
      funext l
      by_cases k : l = j <;> simp [k]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_one,←abs_mul,y,eq]
    exact top _ (mem_univ _)

omit [FiniteDimensional ℝ V] in
theorem basis (v : I → V) (full : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (J : Type) (_ : Fintype J) (f : J → I) (e : Basis J ℝ V),
      v ∘ f = e ∧ ∀ i : I, ∀ j, |e.repr (v i) j| ≤ 1 := by
  obtain ⟨J,a,i,s,l⟩ := exists_linearIndependent' ℝ v
  let _ := Fintype.ofInjective a i
  let b := Basis.mk l (s.trans full).ge
  obtain ⟨f,e,u,d⟩ := select b v a (Basis.coe_mk _ _).symm
  exact ⟨J,inferInstance,f,e,u,d⟩
end Growth.GridCode
end
@[expose] public noncomputable section
namespace Growth.GridCode
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type} [Fintype J] {v : I → V} {f : J → I}
  {e : Basis J ℝ V} {q : ℕ} {x y : I → Fin q} {L : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
open scoped RealInnerProductSpace
omit [FiniteDimensional ℝ V] in
theorem unique (b : v ∘ f = e) (L₀ : 0 < L)
    (h : ∀ i, i ∉ Set.range f → x i = y i)
    (g : ∀ j, |e.repr (∑ i, (L*(((x i).val:ℝ)-(y i).val)) • v i) j| < L) :
    x = y := by
  let c (i : I) := L*(((x i).val:ℝ)-(y i).val)
  have inj : Function.Injective f := Function.Injective.of_comp (f := v) (by rw [b];exact e.injective)
  have sum : ∑ j, c (f j) • e j = ∑ i, c i • v i := by
    apply Fintype.sum_of_injective f inj
    · intro i hi
      simp [c,h i hi]
    intro i
    rw [←b]
    rfl
  funext i
  by_cases a : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := a
    have d := g j
    change |e.repr (∑ i, c i • v i) j| < L at d
    rw [←sum,show (∑ j, c (f j) • e j) = e.equivFun.symm (c ∘ f) from
      (e.equivFun_symm_apply _).symm] at d
    change |e.equivFun (e.equivFun.symm (c ∘ f)) j| < L at d
    rw [LinearEquiv.apply_symm_apply,Function.comp_apply] at d
    unfold c at d
    rw [abs_mul,abs_of_pos L₀] at d
    have m := abs_lt.mp ((mul_lt_mul_iff_right₀ L₀).mp
      (d.trans_eq (mul_one L).symm))
    have u : (x (f j)).val < (y (f j)).val + 1 := by exact_mod_cast (by linarith : ((x (f j)).val:ℝ) < (y (f j)).val+1)
    have w : (y (f j)).val < (x (f j)).val + 1 := by exact_mod_cast (by linarith : ((y (f j)).val:ℝ) < (x (f j)).val+1)
    omega
  exact h i a
end Growth.GridCode
end
@[expose] public noncomputable section
namespace Growth.GridCode
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type} [Fintype J] {v : I → V} {f : J → I}
  {e : Basis J ℝ V} {q : ℕ} {x y : I → Fin q} {L : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
open scoped RealInnerProductSpace
omit [FiniteDimensional ℝ V] in
theorem fibre (Y : Finset (I → Fin q)) (v : I → V)
    (full : Submodule.span ℝ (Set.range v) = ⊤)
    (L₀ : 0 < L)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, ∃ c : I → ℝ, (∑ i, |c i|) < L ∧
      ∑ i, (L*(((x i).val:ℝ)-(y i).val)) • v i = ∑ i, c i • v i) :
    Y.card * q ^ finrank ℝ V ≤ q ^ Fintype.card I := by
  obtain ⟨J,inst,f,e,b,t⟩ := basis v full
  have inj : Function.Injective f := Function.Injective.of_comp (f := v) (by rw [b];exact e.injective)
  let T := ↥(Set.range f)ᶜ
  let d (x : I → Fin q) (i : T) := x i.val
  have size : Y.card ≤ (univ : Finset (T → Fin q)).card := by
    apply card_le_card_of_injOn d (fun _ _ => mem_univ _)
    intro x hx y hy hd
    obtain ⟨c,r,a⟩ := h x hx y hy
    refine unique b L₀ (fun i hi => congrFun hd ⟨i,hi⟩) (fun j => ?_)
    rw [a]
    change |e.coord j (∑ i, c i • v i)| < L
    rw [map_sum]
    apply lt_of_le_of_lt _ r
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun i _ => ?_
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (t i j)
  have eq : Fintype.card (Set.range f) = Fintype.card J :=
    (Fintype.card_congr (Equiv.ofInjective f inj)).symm
  simp only [T,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_compl_set,eq] at size
  rw [finrank_eq_card_basis e]
  exact (Nat.mul_le_mul_right _ size).trans_eq (by
    rw [←pow_add,Nat.sub_add_cancel (Fintype.card_le_of_injective f inj)])
end Growth.GridCode
end
@[expose] public noncomputable section
namespace Growth.GridCode
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type} [Fintype J] {v : I → V} {f : J → I}
  {e : Basis J ℝ V} {q : ℕ} {x y : I → Fin q} {L : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
open scoped RealInnerProductSpace
def point (b : OrthonormalBasis I ℝ H) (L : ℝ) (x : I → Fin q) : H :=
  ∑ i, (L*((x i).val:ℝ)) • b i

omit [FiniteDimensional ℝ H] in
theorem norm_point (b : OrthonormalBasis I ℝ H) (l : 0 ≤ L) (x : I → Fin q) :
    ‖point b L x‖ ≤ Fintype.card I * (L * (q:ℝ)) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _ : I, L * (q:ℝ)) = _ from by simp).le
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,b.orthonormal.1,mul_one,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (x i).isLt.le) l
end Growth.GridCode
end
@[expose] public noncomputable section
namespace Growth.GridCode
open Module Finset
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option maxRecDepth 2200
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {J : Type} [Fintype J] {v : I → V} {f : J → I}
  {e : Basis J ℝ V} {q : ℕ} {x y : I → Fin q} {L : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
open scoped RealInnerProductSpace
theorem bound {Q : Submodule ℝ H} (b : OrthonormalBasis I ℝ H) (T : H ≃ₗᵢ[ℝ] H)
    (Y : Finset (I → Fin q)) (l : 0 < L)
    (c : ∀ x ∈ Y, ∀ y ∈ Y, (Fintype.card I:ℝ) *
      ‖Q.starProjection (T (point b L x - point b L y))‖ < L) :
    Y.card * q ^ finrank ℝ Q ≤ q ^ Fintype.card I := by
  let A := Q.orthogonalProjectionOnto.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  let v (i : I) := A (b i)
  have e (z : Q) : ∑ i, ⟪b i,T.symm z⟫ • v i = z := by
    simp only [v,←map_smul,←map_sum,b.sum_repr']
    simp [A]
  apply fibre Y v _ l
  · intro x hx y hy
    let z := A (point b L x - point b L y)
    refine ⟨fun i => ⟪b i,T.symm z⟫,?_,?_⟩
    · apply lt_of_le_of_lt _ (c x hx y hy)
      change (∑ i, |⟪b i,T.symm z⟫|) ≤ Fintype.card I * ‖(z:H)‖
      apply le_trans _ (show (∑ _ : I, ‖(z:H)‖) = _ from by simp).le
      refine sum_le_sum fun i _ => ?_
      simpa only [b.orthonormal.1,LinearIsometryEquiv.norm_map,one_mul] using
        abs_real_inner_le_norm (b i) (T.symm z)
    rw [e]
    simp only [v,mul_sub,sub_smul,←map_smul,←map_sum,Finset.sum_sub_distrib,point,z]
  rw [eq_top_iff]
  intro z _
  rw [←e z]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
end Growth.GridCode
end

/- Growth project. Active dimension from steering.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeringCode
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
open AffineTracking GridCode Steering PartialSteer
variable {Λ : Type} {ℓ : Word Γ H → Λ} {D₀ : Finset Λ} {q : ℕ}
omit [FiniteDimensional ℝ H] in
theorem near (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] {x : H} (h : Tube Qᗮ R r x) :
    ‖Q.starProjection x‖ ≤ r := by
  obtain ⟨v,_,t⟩ := h
  have u := Q.norm_starProjection_apply_le (x - v)
  rw [map_sub,Submodule.starProjection_apply Q v,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.property,
    Submodule.coe_zero,sub_zero] at u
  rw [dist_eq_norm] at t
  exact u.trans t

theorem cell [DecidableEq Λ] {I' : Type} [Fintype I'] (b : OrthonormalBasis I' ℝ H)
    (f : (I' → Fin q) → Word Γ H) (L₀ : 0 < L) (o : 1 ≤ r)
    (space : (Fintype.card I':ℝ)*(3*r) < L)
    (h : ∀ x, Tube Qᗮ R r (f x • point b L x))
    (c : ∀ x y, ℓ (f x) = ℓ (f y) →
      dist (f x • point b L y) (f y • point b L y) ≤ 1/2)
    (t : Λ) :
    #{x | ℓ (f x) = t} * q ^ finrank ℝ Q ≤ q ^ Fintype.card I' := by
  let X := univ.filter fun x => ℓ (f x) = t
  by_cases e : X.Nonempty
  · obtain ⟨x₀,h₀⟩ := e
    have same (x) (h₁ : x ∈ X) :
        ‖Q.starProjection (f x₀ • point b L x)‖ ≤ r + 1/2 := by
      have a := c x₀ x ((mem_filter.mp h₀).2.trans (mem_filter.mp h₁).2.symm)
      rw [dist_eq_norm] at a
      have u := (Q.norm_starProjection_apply_le _).trans a
      rw [map_sub] at u
      linarith only [near Q (h x),u,norm_sub_norm_le (Q.starProjection (f x₀ • point b L x))
        (Q.starProjection (f x • point b L x))]
    apply GridCode.bound (Q:=Q) b (lin Γ H (f x₀)) _ L₀
    intro x hx y hy
    apply lt_of_le_of_lt _ space
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [map_sub,show lin Γ H (f x₀) (point b L x) - lin Γ H (f x₀) (point b L y) =
      f x₀ • point b L x - f x₀ • point b L y by
        rw [LabelledMotion.linear (f x₀) (point b L x),
          LabelledMotion.linear (f x₀) (point b L y),add_sub_add_right_eq_sub],map_sub]
    exact (norm_sub_le ..).trans (by linarith only [o,same x hx,same y hy])
  change X.card * _ ≤ _
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,zero_mul]
  exact Nat.zero_le _
end Growth.SteeringCode
end
@[expose] public noncomputable section
namespace Growth.SteeringCode
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
open AffineTracking GridCode Steering PartialSteer
variable {Λ : Type} {ℓ : Word Γ H → Λ} {D₀ : Finset Λ} {q : ℕ}
theorem count_sum [DecidableEq Λ] {I' : Type} [Fintype I'] {p : ℕ} (f : (I' → Fin q) → Λ)
    (m : ∀ x, f x ∈ D₀) (q₀ : 0 < q)
    (h : ∀ t ∈ D₀, #{x | f x = t} * q^p ≤ q ^ Fintype.card I') :
    q ^ p ≤ D₀.card := by
  have g := card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=D₀) (fun x _ => m x)
  have d := sum_le_sum h
  rw [←sum_mul,←g,card_univ,Fintype.card_fun,Fintype.card_fin,sum_const,
    smul_eq_mul,mul_comm D₀.card] at d
  exact Nat.le_of_mul_le_mul_left d (by positivity)

theorem count_bound (h : Steer (words Y) Qᗮ n R r)
    (l : ∀ w ∈ Y^n, ℓ w ∈ D₀)
    (a : ∀ u ∈ Y^n, ∀ v ∈ Y^n, ℓ u = ℓ v →
      ∀ z : H, ‖z‖ ≤ R → dist (u • z) (v • z) ≤ 1/2)
    (L₀ : 0 < L) (o : 1 ≤ r) (q₀ : 0 < q)
    (space : (finrank ℝ H:ℝ)*(3*r) < L)
    (room : (finrank ℝ H:ℝ)*(L*(q:ℝ)) ≤ R) :
    q ^ finrank ℝ Q ≤ D₀.card := by
  let I' := Fin (finrank ℝ H)
  let b : OrthonormalBasis I' ℝ H := stdOrthonormalBasis ℝ H
  have size (x : I' → Fin q) : ‖point b L x‖ ≤ R := by
    apply (norm_point b L₀.le _).trans
    simpa only [I',Fintype.card_fin] using room
  choose f u v using fun x => h _ (size x)
  apply count_sum (fun x => ℓ (f x)) (fun x => l _ (u x)) q₀
  exact fun t _ => cell (ℓ:=ℓ) b f L₀ o
    (by simpa only [I',Fintype.card_fin] using space) v
    (fun x y c => a _ (u x) _ (u y) c _ (size y)) t
end Growth.SteeringCode
end
@[expose] public noncomputable section
namespace Growth.SteeringCode
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction BottomTrace BGT.Gap BGT.Gap.Power LabelledMotion
open scoped LabelledMotion
variable {G : Type} [Group G] {g L D r R : ℝ} {u : I → Word G E}
  {X : Finset (Word G E)} {z : Word G E} {k m : ℕ}
open SteeringSteps SteeredCount
open Real (exp log)
set_option exponentiation.threshold 2000000000
set_option maxRecDepth 4500
variable {j i : ℕ} {W T : ℝ}
open SampleBasis JumpCenters SteeringPrices
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {F : Finset Γ}
  {f : I → Γ} {b₀ : Γ → E} {x₀ : E} {K : ℝ}
open MovingCenter
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : H →ₗᵢ[ℝ] E} {V : Γ → Rot H} {Q : Submodule ℝ H}
  {Y : Finset (Word Γ H)} {w₀ w₁ : Word Γ H} {g₀ : Γ} {δ : ℝ}
open AffineTracking GridCode Steering PartialSteer
variable {Λ : Type} {ℓ : Word Γ H → Λ} {D₀ : Finset Λ} {q : ℕ}
theorem cost (h : Input F U b₀ J V W K) (e : Active F U b₀ J V W Q)
    {π : Γ → Λ} (l : ∀ g ∈ F^(count W 23000), π g ∈ D₀)
    (a : ∀ u ∈ F^(count W 23000), ∀ v ∈ F^(count W 23000), π u = π v →
      ‖op (U u)-op (U v)‖ ≤ close W ∧ ‖b₀ u-b₀ v‖ ≤ close W) :
    (1000*log W)*finrank ℝ Q ≤ log D₀.card := by
  have t : 3 ≤ W := (by norm_num : (3:ℝ) ≤ 30000).trans h.large
  have o : 1 < W := by linarith
  have b : 2 ≤ W := by linarith
  have := zero_lt_one.trans o
  have c : 0 < count W 1000 := Nat.ceil_pos.mpr (by positivity)
  have s := edge o.le (by decide : 10000 ≤ 10300)
  have v := e.steer (W^10000) (W^8000) (by positivity) s (edge o.le (by decide))
  have y : (SteeringPrices.count W 23000:ℝ) ≤ W^25000 :=
    (step b _).trans (edge o.le (by decide))
  have r : count W 1000 ^ finrank ℝ Q ≤ D₀.card := by
    apply count_bound (ℓ:=π ∘ lab Γ H) v _ _ (by positivity : 0 < W^8500)
      (one_le_pow₀ o.le) c
    · apply lt_of_le_of_lt (mul_le_mul h.rank (mul_le_mul_of_nonneg_right t
        (show 0 ≤ W^8000 by positivity)) (by positivity) (by positivity))
      rw [←pow_succ',←pow_succ']
      exact pow_lt_pow_right₀ o (by decide)
    · apply le_trans (mul_le_mul h.rank (mul_le_mul_of_nonneg_left (step b 1000)
        (show 0 ≤ W^8500 by positivity)) (by positivity) (by positivity))
      rw [←pow_add,←pow_succ']
      exact edge o.le (by decide)
    · exact fun u u₀ => l _ (h.follows u₀).label
    intro u u₀ w w₀ q z size
    obtain ⟨p,k⟩ := a _ (h.follows u₀).label _ (h.follows w₀).label q
    exact h.agreement y u₀ w₀ p k z (size.trans s)
  have n := Real.log_le_log (show 0 < (count W 1000:ℝ)^finrank ℝ Q by positivity)
    (show (count W 1000:ℝ)^finrank ℝ Q ≤ D₀.card by exact_mod_cast r)
  rw [Real.log_pow,mul_comm] at n
  apply le_trans _ n
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have x := Real.log_le_log (show 0 < W^1000 by positivity) (Nat.le_ceil _)
  rw [Real.log_pow] at x
  norm_num only [Nat.cast_ofNat] at x
  exact x
end Growth.SteeringCode
end
