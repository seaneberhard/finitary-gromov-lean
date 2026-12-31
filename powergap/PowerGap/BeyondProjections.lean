/- Growth project. Polar correction on a family of subspaces, as in PowerGap.FrontBandPolar.
   Apache-2.0. -/
module
public import PowerGap.Adjust
public import PowerGap.Cap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Instances.Matrix
public import PowerGap.WeightedWords
public import PowerGap.Rotations
public import PowerGap.BeyondOrbit
public import PowerGap.BeyondNormalTests
public import Mathlib.Analysis.Normed.Affine.Isometry
public import PowerGap.Polar

@[expose] public noncomputable section
namespace Growth.CompressedTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
set_option maxHeartbeats 750000
variable {G Γ E I : Type} [Group G] [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : I → Submodule ℝ E} {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {δ ε σ : ℝ} {n m : ℕ}
-- The polar correction in PowerGap.FrontBandPolar, using the earlier general lemmas.
theorem correct {Q : Submodule ℝ E} {U : Rot E} (v : commError Q.starProjection U ≤ δ)
    (sm : δ < 1) : ∃ Y : Rot Q, Shadows Q.subtypeₗᵢ U Y (2*δ) := by
  have p := (commError_nonneg _ _).trans v
  have h := compressed_action v
  have r (x : Q) : (1-δ)*‖x‖ ≤ ‖compress Q (op U) x‖ := by
    have a := (norm_sub_norm_le _ _).trans (h x)
    rw [U.norm_map] at a
    change ‖x‖ - ‖compress Q (op U) x‖ ≤ δ*‖x‖ at a
    linarith only [a]
  obtain ⟨Y,e⟩ := polar _ p sm ((compress_le Q _).trans (norm_op U)) r
  refine ⟨Y,fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (Q.subtypeₗᵢ (compress Q (op U) x)),two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h x) ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact (op Y-compress Q (op U)).le_of_opNorm_le e x

theorem cost {Q : Submodule ℝ E} {U : Rot E} {Y : Rot Q}
    (v : Shadows Q.subtypeₗᵢ U Y δ) (near : ‖op Y-1‖ ≤ ε) (p : 0 ≤ δ) :
    ‖(op U-1)*Q.starProjection‖ ≤ δ+ε := by
  have ep := (norm_nonneg _).trans near
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y : Q := ⟨Q.starProjection x,Q.starProjection_apply_mem x⟩
  have hy : ‖y‖ ≤ ‖x‖ :=
    (Q.starProjection.le_of_opNorm_le Q.starProjection_norm_le x).trans (one_mul _).le
  change ‖U (Q.subtypeₗᵢ y) - Q.subtypeₗᵢ y‖ ≤ _
  rw [← sub_add_sub_cancel _ (Q.subtypeₗᵢ (Y y))]
  apply (norm_add_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (add_nonneg p ep))
  rw [← map_sub,LinearIsometry.norm_map,add_mul]
  exact add_le_add (v y) ((op Y - 1).le_of_opNorm_le near y)

abbrev Extension (Γ : Type) (P : I → Submodule ℝ E) := Γ × (∀ i, Rot (P i))

def old (Γ : Type) [Group Γ] (P : I → Submodule ℝ E) : Extension Γ P →* Γ :=
  MonoidHom.fst _ _

def test (Γ : Type) [Group Γ] (P : I → Submodule ℝ E) (i : I) :
    Extension Γ P →* Rot (P i) where
  toFun x := x.2 i
  map_mul' _ _ := rfl
  map_one' := rfl

def approx (V : Γ →* Rot E) (P : I → Submodule ℝ E) (δ : ℝ) (x : Extension Γ P) :=
  ∀ i, Shadows (P i).subtypeₗᵢ (V (old Γ P x)) (test Γ P i x) δ
end Growth.CompressedTests
end
@[expose] public noncomputable section
namespace Growth.CompressedTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
set_option maxHeartbeats 750000
variable {G Γ E I : Type} [Group G] [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : I → Submodule ℝ E} {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {δ ε σ : ℝ} {n m : ℕ}
omit [FiniteDimensional ℝ E]
variable {Y : Finset (Extension Γ P)} {x : Extension Γ P}

theorem unit (p : 0 ≤ δ) : approx V P δ 1 := by
  intro i y
  rw [map_one,map_one,map_one]
  change ‖(P i).subtypeₗᵢ y - (P i).subtypeₗᵢ y‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

theorem reverse (h : approx V P δ x) : approx V P δ x⁻¹ := by
  intro i
  rw [map_inv,map_inv,map_inv]
  exact (h i).symm

theorem extend (h : ∀ x ∈ Y, approx V P δ x) (p : x ∈ Y^n) :
    approx V P (n*δ) x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at p
    rw [p,Nat.cast_zero,zero_mul]
    exact unit le_rfl
  | succ n ih =>
    rw [pow_succ'] at p
    obtain ⟨g,hg,f,hf,rfl⟩ := mem_mul.mp p
    intro i
    rw [map_mul (old Γ P),map_mul V,map_mul (test Γ P i),Nat.cast_succ,add_mul,one_mul]
    exact (h g hg i).mul (ih hf i)

theorem lifts (eq : Y.image (old Γ P) = X) (p : x ∈ Y^n) : old Γ P x ∈ X^n := by
  rw [← eq,← image_pow]
  exact mem_image_of_mem _ p

theorem image (eq : Y.image (old Γ P) = X) :
    Y.image (π.comp (old Γ P)) = X.image π := by
  rw [← eq,image_image]
  rfl

theorem through (p : 0 ≤ δ) (q : 0 ≤ σ)
    (eq : Y.image (old Γ P) = X) (h : ∀ x ∈ Y, approx V P δ x)
    (agree : ∀ g ∈ X^n, ∀ f ∈ X^n, π g = π f → ‖op (V g) - op (V f)‖ ≤ σ)
    (i : I) (x : Extension Γ P) (hx : x ∈ Y^n) (y : Extension Γ P) (hy : y ∈ Y^n)
    (e : (π.comp (old Γ P)) x = (π.comp (old Γ P)) y) :
    ‖op (test Γ P i x) - op (test Γ P i y)‖ ≤ 2*(n*δ)+σ :=
  (extend h hx i).pullback (extend h hy i) (by positivity) q
    (agree _ (lifts eq hx) _ (lifts eq hy) e)
end Growth.CompressedTests
end
@[expose] public noncomputable section
namespace Growth.CompressedTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
set_option maxHeartbeats 750000
variable {G Γ E I : Type} [Group G] [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : I → Submodule ℝ E} {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {δ ε σ : ℝ} {n m : ℕ}
theorem choose (s : Alphabet X) (p : 0 ≤ δ) (small : δ < 1)
    (h : ∀ x ∈ X, ∀ i, commError (P i).starProjection (V x) ≤ δ) :
    ∃ Y : Finset (Extension Γ P), Alphabet Y ∧ Y.image (old Γ P) = X ∧
      ∀ x ∈ Y, approx V P (2*δ) x := by
  have one (g : Γ) : ∃ y : Extension Γ P, old Γ P y = g ∧ (g ∈ X → approx V P (2*δ) y) := by
    by_cases hg : g ∈ X
    · choose f hf using fun i => correct (h g hg i) small
      exact ⟨⟨g,f⟩,rfl,fun _ => hf⟩
    · exact ⟨⟨g,1⟩,rfl,fun v => (hg v).elim⟩
  choose f hf ap using one
  let Y := insert 1 ((X.image f) ∪ (X.image f)⁻¹)
  have desc {g : Extension Γ P} :
      g ∈ Y ↔ g = 1 ∨ (∃ x ∈ X, f x = g) ∨ ∃ x ∈ X, (f x)⁻¹ = g := by
    simp only [Y,mem_insert,mem_union,mem_image,Finset.mem_inv]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩
      exact ⟨_,hu,e⟩
    · rintro ⟨u,hu,e⟩
      exact ⟨_,⟨_,hu,rfl⟩,e⟩
  have src (g) (hg : g ∈ Y) : old Γ P g ∈ X ∧ approx V P (2*δ) g := by
    rcases desc.mp hg with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨by rw [map_one];exact s.unit,unit (by positivity)⟩
    · exact ⟨by rw [hf];exact hx,ap x hx⟩
    · exact ⟨by rw [map_inv,hf];exact s.inv _ hx,reverse (ap x hx)⟩
  refine ⟨Y,⟨desc.mpr (.inl rfl),?_⟩,?_,fun g h => (src g h).2⟩
  · intro g hg
    rw [desc]
    rcases desc.mp hg with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · simp
    · exact .inr (.inr ⟨_,hx,rfl⟩)
    · rw [inv_inv]
      exact .inr (.inl ⟨_,hx,rfl⟩)
  · ext y
    rw [mem_image]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (src g hg).1
    intro hy
    exact ⟨_,desc.mpr (.inr (.inl ⟨y,hy,rfl⟩)),hf y⟩
end Growth.CompressedTests
end


/- Growth project. Testing every projection in a family using a list of length the dimension.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BoundedCoordinates
open Finset Module
open scoped Classical RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] {S : Set E}
    {r δ ε : ℝ}
set_option maxHeartbeats 950000
theorem bounded (e : Basis I ℝ E) (h : ∀ x ∈ S, ‖x‖ ≤ 1) :
    BddAbove {y : ℝ | ∃ v : I → E, (∀ i, v i ∈ S) ∧ |e.det v| = y} := by
  have ct : Continuous (fun v : I → E => |e.det v|) := by
    apply Continuous.abs
    change Continuous (fun v : I → E => (e.toMatrix v).det)
    apply Continuous.matrix_det
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  refine ((isCompact_closedBall (0:I → E) 1).bddAbove_image ct.continuousOn).mono ?_
  rintro y ⟨v,hv,rfl⟩
  exact ⟨v,by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i => h _ (hv i),rfl⟩

theorem select (e : Basis I ℝ E) (h : ∀ x ∈ S, ‖x‖ ≤ 1)
    (start : ∃ v : I → E, (∀ i, v i ∈ S) ∧ 0 < |e.det v|) :
    ∃ v : I → E, (∀ i, v i ∈ S) ∧ 0 < |e.det v| ∧
    ∀ w : I → E, (∀ i, w i ∈ S) → |e.det w| ≤ 2*|e.det v| := by
  let D := {y : ℝ | ∃ v : I → E, (∀ i, v i ∈ S) ∧ |e.det v| = y}
  obtain ⟨u,hu,up⟩ := start
  have p : 0 < sSup D := up.trans_le (le_csSup (bounded e h) ⟨u,hu,rfl⟩)
  obtain ⟨_,⟨v,hv,rfl⟩,vmax⟩ := exists_lt_of_lt_csSup
    (show D.Nonempty from ⟨_,u,hu,rfl⟩) (half_lt_self p)
  refine ⟨v,hv,(half_pos p).trans vmax,fun w hw => ?_⟩
  exact (le_csSup (bounded e h) ⟨w,hw,rfl⟩).trans (by linarith only [vmax])
end Growth.BoundedCoordinates
end
@[expose] public noncomputable section
namespace Growth.BoundedCoordinates
open Finset Module
open scoped Classical RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] {S : Set E}
    {r δ ε : ℝ}
set_option maxHeartbeats 950000
theorem coords (e : Basis I ℝ E) (h : ∀ x ∈ S, ‖x‖ ≤ 1)
    (start : ∃ v : I → E, (∀ i, v i ∈ S) ∧ 0 < |e.det v|) :
    ∃ b : Basis I ℝ E, (∀ i, b i ∈ S) ∧
      ∀ x ∈ S, ∀ i, |b.repr x i| ≤ 2 := by
  obtain ⟨v,hv,p,high⟩ := select e h start
  have nz := abs_pos.mp p
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr nz)
  let b := Basis.mk li sp.ge
  refine ⟨b,?_,?_⟩
  · simpa only [b,Basis.coe_mk] using hv
  intro x hx i
  have u : ∀ j : I, Function.update v i x j ∈ S := by
    intro j
    by_cases e : j = i
    · simpa only [e,Function.update_self]
    · rw [Function.update_of_ne e]
      exact hv j
  have d : e.det v * b.repr x i = e.det (Function.update v i x) := by
    exact DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update li sp.ge i) x
  have q := high _ u
  rw [← d,abs_mul,mul_comm (2:ℝ)] at q
  exact le_of_mul_le_mul_left q p

theorem robust (e : OrthonormalBasis I ℝ E) (h : ∀ x ∈ S, ‖x‖ ≤ 1)
    (small : ∀ x, ‖x‖ ≤ r → x ∈ S) (p : 0 < r) :
    ∃ b : Basis I ℝ E, (∀ i, b i ∈ S) ∧
      ∀ x ∈ S, ∀ i, |b.repr x i| ≤ 2 := by
  let w : I → ℝˣ := fun _ => Units.mk0 r p.ne'
  let f := e.toBasis.unitsSMul w
  refine coords e.toBasis h ⟨f,?_,abs_pos.mpr (e.toBasis.isUnit_det f).ne_zero⟩
  intro i
  apply small
  unfold f
  rw [Basis.unitsSMul_apply,Units.smul_def]
  change ‖r • e i‖ ≤ r
  rw [norm_smul,e.orthonormal.1,Real.norm_eq_abs,abs_of_pos p,mul_one]
end Growth.BoundedCoordinates
end
@[expose] public noncomputable section
namespace Growth.BoundedCoordinates
open Finset Module
open scoped Classical RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] {S : Set E}
    {r δ ε : ℝ}
set_option maxHeartbeats 950000
omit [FiniteDimensional ℝ E] [DecidableEq I] in
theorem expand (b : Basis I ℝ E) (x : E) (f : E →L[ℝ] E)
    (c : ∀ i, |b.repr x i| ≤ 2) (h : ∀ i, ‖f (b i)‖ ≤ ε) :
    ‖f x‖ ≤ (Fintype.card I:ℝ)*(2*ε) := by
  have s := congrArg f (b.sum_repr x)
  rw [map_sum] at s
  rw [← s]
  refine (norm_sum_le _ _).trans ?_
  have q (i : I) : ‖f (b.repr x i • b i)‖ ≤ 2*ε := by
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (c i) (h i) (norm_nonneg _) (by norm_num)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => q i)

theorem list (T : Set (Submodule ℝ E)) (ne : T.Nonempty)
    (p : 0 < r) (le : r ≤ 1) :
    ∃ g : Fin (finrank ℝ E) → Submodule ℝ E, (∀ i, g i ∈ T) ∧
    ∀ ε : ℝ, 2*r ≤ ε → ∀ f : E →L[ℝ] E, ‖f‖ ≤ 2 →
      (∀ i, ‖f*(g i).starProjection‖ ≤ ε) →
      ∀ P ∈ T, ‖f*P.starProjection‖ ≤ (finrank ℝ E:ℝ)*(2*ε) := by
  let S : Set E := {x | ‖x‖ ≤ r ∨ ‖x‖ ≤ 1 ∧ ∃ P ∈ T, x ∈ P}
  have h (x) (hx : x ∈ S) : ‖x‖ ≤ 1 := Or.elim hx (fun u => u.trans le) And.left
  obtain ⟨b,hb,c⟩ := robust (stdOrthonormalBasis ℝ E) h (fun _ u => Or.inl u) p
  have pick (i) : ∃ P ∈ T, ‖b i‖ ≤ r ∨ b i ∈ P := by
    rcases hb i with u|⟨_,P,hP,v⟩
    · obtain ⟨P,hP⟩ := ne
      exact ⟨P,hP,.inl u⟩
    · exact ⟨P,hP,.inr v⟩
  choose g hg w using pick
  refine ⟨g,hg,?_⟩
  intro ε eps f small on P hp
  have ep : 0 ≤ ε := by linarith only [eps,p]
  have a (i) : ‖f (b i)‖ ≤ ε := by
    rcases w i with low | inc
    · exact (f.le_of_opNorm_le small _).trans
        ((mul_le_mul_of_nonneg_left low (by norm_num)).trans eps)
    · have j := (f * (g i).starProjection).le_of_opNorm_le (on i) (b i)
      change ‖f ((g i).starProjection (b i))‖ ≤ _ at j
      rw [Submodule.starProjection_eq_self_iff.mpr inc] at j
      exact j.trans (mul_le_of_le_one_right ep (h _ (hb i)))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have m : P.starProjection x ∈ S := by
    have z := P.starProjection.le_of_opNorm_le P.starProjection_norm_le x
    rw [hx,mul_one] at z
    exact Or.inr ⟨z,P,hp,P.starProjection_apply_mem x⟩
  change ‖f (P.starProjection x)‖ ≤ _
  simpa only [Fintype.card_fin] using expand b _ f (c _ m) a
end Growth.BoundedCoordinates
end

/- Growth project. A short detection test forces a bound on the number of labels.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FailsDetection
open Finset Module BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Walks BGT.Spectral
open scoped Pointwise Classical
set_option maxHeartbeats 850000
variable {Γ G E : Type} [Group Γ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Γ →* G} {V : Γ →* (E ≃ₗᵢ[ℝ] E)} {X : Finset Γ}
    {m n a r R p d h : ℕ} {δ : ℝ}
def Detects (X : Finset Γ) (π : Γ →* G) (V : Γ →* (E ≃ₗᵢ[ℝ] E)) (m : ℕ) :=
  ∀ x ∈ X^m, ‖op (V x)-1‖ ≤ 1/100 → π x = 1

theorem left (U Z : (E ≃ₗᵢ[ℝ] E)) :
    ‖op (U⁻¹*Z)-1‖ ≤ ‖op U-op Z‖ := by
  have e : op (U⁻¹*Z) - 1 = op (U⁻¹)*(op Z-op U) := by
    rw [mul_sub,← map_mul op,← map_mul op,inv_mul_cancel,map_one]
  rw [e,norm_sub_rev (op U) (op Z)]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) (norm_op _))

theorem spacing (s : Alphabet X) (test : Detects X π V m) (room : a+a ≤ m)
    {x y : Γ} (hx : x ∈ X^a) (hy : y ∈ X^a) (ne : π x ≠ π y) :
    1/100 < ‖op (V x)-op (V y)‖ := by
  by_contra! bad
  have c : π (x⁻¹*y) = 1 := by
    apply test _ (mem_power_le s.unit (inv_power s.inv hx) hy room)
    rw [map_mul V,map_inv V]
    exact (left _ _).trans bad
  rw [map_mul,map_inv,inv_mul_eq_one] at c
  exact ne c

theorem select (s : Alphabet X) (test : Detects X π V m) (room : a+a ≤ m) :
    ∃ W : Finset ((E ≃ₗᵢ[ℝ] E)), W ⊆ (X^a).image V ∧
      W.card = ((X.image π)^a).card ∧
      (∀ U ∈ W, ∀ Z ∈ W, U ≠ Z → 1/100 < ‖op U-op Z‖) ∧
      (∀ x ∈ X^a, ∃ y ∈ X^a, π x = π y ∧ V y ∈ W) := by
  let B := (X.image π)^a
  have lift (g : G) : ∃ x : Γ, g ∈ B → x ∈ X^a ∧ π x = g := by
    by_cases hg : g ∈ B
    · unfold B at hg
      rw [← image_pow] at hg
      obtain ⟨x,hx,q⟩ := mem_image.mp hg
      exact ⟨x,fun _ => ⟨hx,q⟩⟩
    exact ⟨1,fun v => (hg v).elim⟩
  choose f hf using lift
  have far {u v : G} (hu : u ∈ B) (hv : v ∈ B) (n : u ≠ v) :
      1/100 < ‖op (V (f u))-op (V (f v))‖ := by
    apply spacing s test room (hf u hu).1 (hf v hv).1
    rwa [(hf u hu).2,(hf v hv).2]
  refine ⟨B.image (V ∘ f),?_,card_image_of_injOn ?_,?_,?_⟩
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    exact mem_image_of_mem V (hf u hu).1
  · intro u hu v hv e
    by_contra ne
    have l := far hu hv ne
    rw [show V (f u) = V (f v) from e,sub_self,norm_zero] at l
    norm_num at l
  · intro U hU Z hZ ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hZ
    exact far hu hv (fun q => ne (congrArg (V ∘ f) q))
  · intro x hx
    have z : π x ∈ B := by
      unfold B
      rw [← image_pow]
      exact mem_image_of_mem _ hx
    exact ⟨_,(hf _ z).1,(hf _ z).2.symm,mem_image_of_mem (V ∘ f) z⟩
end Growth.FailsDetection
end
@[expose] public noncomputable section
namespace Growth.FailsDetection
open Finset Module BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Walks BGT.Spectral
open scoped Pointwise Classical
set_option maxHeartbeats 850000
variable {Γ G E : Type} [Group Γ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Γ →* G} {V : Γ →* (E ≃ₗᵢ[ℝ] E)} {X : Finset Γ}
    {m n a r R p d h : ℕ} {δ : ℝ}
theorem products (s : Alphabet X) {W : Finset ((E ≃ₗᵢ[ℝ] E))}
    (sub : W ⊆ (X^R).image V) :
    (symmetric W)^p ⊆ (X^(R*p)).image V := by
  have b : symmetric W ⊆ (X^R).image V := by
    intro U hU
    simp only [symmetric,mem_insert,mem_union,Finset.mem_inv] at hU
    rcases hU with rfl|h|⟨Z,hZ,rfl⟩
    · exact mem_image.mpr ⟨1,one_mem_pow s.unit,map_one _⟩
    · exact sub h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hZ)
    exact mem_image.mpr ⟨_,inv_power s.inv hx,map_inv V _⟩
  rw [pow_mul,image_pow]
  exact pow_subset_pow_left b

variable [FiniteDimensional ℝ E]

theorem bounds (s : Alphabet X) (test : Detects X π V m) (room : R*p+R*p ≤ m)
    (pp : 0 < p) (size : 4*finrank ℝ E ≤ d)
    (agree : ∀ x ∈ X^m, ∀ y ∈ X^m, π x = π y → ‖op (V x)-op (V y)‖ ≤ δ)
    (limit : δ ≤ ((p:ℝ)^100)⁻¹) (pk : RotationPacking p d h) :
    ((X.image π)^R).card < h := by
  have ri : R ≤ R*p := Nat.le_mul_of_pos_right _ pp
  obtain ⟨W,sub,n,sep,_⟩ := select s test (show R+R ≤ m by omega)
  obtain ⟨Z,_,_,far,cover⟩ := select s test room
  let B := Z.image op
  have bs (U) (hu : U ∈ B) : ‖U‖ ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact norm_op _
  have bp (U) (hu : U ∈ B) (Y) (hy : Y ∈ B) (ne : U ≠ Y) :
      1/1000 < ‖U-Y‖ := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
    exact lt_trans (by norm_num)
      (far x hx y hyy (fun e => ne (congrArg op e)))
  have hB := norm_packing B (fun x => x) bs (fun x hx y hy ne => (bp x hx y hy ne).le)
  rw [end_dim] at hB
  rw [← n]
  apply pk W B (by omega) (hB.trans (Nat.pow_le_pow_right (by decide) ?_))
    (fun x hx y hy ne => lt_trans (by norm_num) (sep x hx y hy ne)) bp
  · intro U hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (products s sub hu)
    obtain ⟨y,hy,e,q⟩ := cover x hx
    have l := pow_subset_pow_right s.unit (by omega : R*p ≤ m)
    exact ⟨_,mem_image_of_mem op q,(agree x (l hx) y (l hy) e).trans limit⟩
  · simpa only [mul_pow,show (4:ℕ)^2=16 by decide] using Nat.pow_le_pow_left size 2
end Growth.FailsDetection
end

/- Growth project. From volume growth and packing to simultaneous small displacement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TestCosts
open SingleWitness
variable {m p r t : ℕ} {x : ℝ} (big : 4 ≤ x)
set_option maxHeartbeats 600000
include big

theorem loss : x^2*(2*(x^8)⁻¹) ≤ (x^4)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm,← pow_add]
  have a : 2 ≤ x^2 := by nlinarith only [big]
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by rw [← pow_add])

theorem precision : 2*(x*(2*(x^8)⁻¹))+(x^3)⁻¹ ≤ x⁻¹ := by
  have hp : 0 < x := by linarith
  have le : 2*(x*(2*(x^8)⁻¹)) ≤ (x^4)⁻¹ := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [big]) (by positivity)).trans (loss big)
  have a (i : ℕ) (hi : 2 ≤ i) : 2*(x^i)⁻¹ ≤ x⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hp,one_mul]
    exact (show 2*x ≤ x^2 by nlinarith only [big]).trans
      (pow_le_pow_right₀ (by linarith) hi)
  linarith only [le,a 4 (by decide),a 3 (by decide)]

theorem final_bound {z : ℝ} (h : z ≤ x) :
    z*(2*(2*(x^4)⁻¹)) ≤ x⁻¹ := by
  have hp : 0 < x := by linarith
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) hp,one_mul]
  have l := mul_le_mul_of_nonneg_left (show 4 ≤ x^2 by nlinarith only [big]) (sq_nonneg x)
  linarith only [l]
end Growth.TestCosts
end
@[expose] public noncomputable section
namespace Growth.TestCosts
open SingleWitness
variable {m p r t : ℕ} {x : ℝ} (big : 4 ≤ x)
set_option maxHeartbeats 600000
theorem precision_of_nat (big : 4 ≤ m) (pp : 0 < p) (fit : p^100 ≤ m) :
    2*((m:ℝ)*(2*((m:ℝ)^8)⁻¹))+((m:ℝ)^3)⁻¹ ≤ ((p:ℝ)^100)⁻¹ := by
  refine (precision (by exact_mod_cast big)).trans ?_
  have bp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact (inv_le_inv₀ bp (by positivity)).mpr (by exact_mod_cast fit)

theorem dimension (h : Cost m t r) : 2^r ≤ m :=
  (Nat.le_self_pow (by decide) _).trans h.time

theorem letters (big : 4 ≤ m) : ((m:ℝ)^8)⁻¹ < 1 ∧ ((m:ℝ)^4)⁻¹ ≤ 1 := by
  have a : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact ⟨inv_lt_one_of_one_lt₀ (one_lt_pow₀ a (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ a.le)⟩
end Growth.TestCosts
end
@[expose] public noncomputable section
namespace Growth.AllProjections
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
open ActiveLabels CompressedTests TerminalModel SingleWitness
set_option maxHeartbeats 1250000
variable {G Γ E I : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset G}
    {P : I → Submodule ℝ E} {X : Finset Γ} {Y : Finset G}
    {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p H₀ a b c T D l k e L j : ℕ} {H α : ℝ}
structure Data (S Y : Finset G) (e L m b d r : ℕ) : Prop where
  normal : (gen Y).Normal
  short : Y ⊆ S^b
  length : b ≤ L
  enough : b*(2*e^10 + m^2) ≤ L
  big : 4 ≤ m
  cost : Cost m (e^10) r
  volume : ∃ R p H₀ : ℕ, RotationPacking p d H₀ ∧ 0 < p ∧ R*p+R*p ≤ m ∧
    p^100 ≤ m ∧ H₀ ≤ (Y^R).card

theorem witness (s : Alphabet X) (eq : X.image π = Y) (q : Data S Y e L m b d r)
    (rank : 4*finrank ℝ E ≤ d)
    (agree : ∀ g ∈ X^m, ∀ f ∈ X^m, π g = π f →
      ‖op (V g)-op (V f)‖ ≤ 2*((m:ℝ)*(2*((m:ℝ)^8)⁻¹))+((m:ℝ)^3)⁻¹) :
    ∃ x ∈ X^m, π x ≠ 1 ∧ ‖op (V x)-1‖ ≤ 1/100 := by
  by_contra! bad
  have det : FailsDetection.Detects X π V m :=
    fun x hx low => Classical.byContradiction fun ne => low.not_gt (bad x hx ne)
  obtain ⟨R,p,H₀,packing,pos,len,prec,count⟩ := q.volume
  have u := FailsDetection.bounds s det len pos rank agree
    (TestCosts.precision_of_nat q.big pos prec) packing
  rw [eq] at u
  exact count.not_gt u
end Growth.AllProjections
end
@[expose] public noncomputable section
namespace Growth.AllProjections
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
open ActiveLabels CompressedTests TerminalModel SingleWitness
set_option maxHeartbeats 1250000
variable {G Γ E I : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset G}
    {P : I → Submodule ℝ E} {X : Finset Γ} {Y : Finset G}
    {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p H₀ a b c T D l k e L j : ℕ} {H α : ℝ}
theorem asSet (Z : Finset Γ) (n : ℕ) [q : DecidableEq Γ] : balls Z n = ↑(Z^n) := by
  have e : q = Classical.typeDecidableEq Γ := Subsingleton.elim _ _
  subst q
  rfl

omit [FiniteDimensional ℝ E] in
theorem extension_set (Z : Finset (Extension Γ P)) (n : ℕ) :
    balls Z n = ↑(Z^n) := asSet Z n

theorem family [Fintype I] [Nonempty I] (h : Terminal S D l k e L j a c T H α)
    (s : Alphabet X) (eq : X.image π = Y) (q : Data S Y e L m b d r)
    (sz : Fintype.card I ≤ 2^r)
    (agree : ∀ g ∈ X^m, ∀ f ∈ X^m, π g = π f →
      ‖op (V g)-op (V f)‖ ≤ ((m:ℝ)^3)⁻¹)
    (rank : ∀ i, 4*finrank ℝ (P i) ≤ d)
    (st : ∀ x ∈ X, ∀ i, commError (P i).starProjection (V x) ≤ ((m:ℝ)^8)⁻¹) :
    ∃ x ∈ X^(m^2), π x ≠ 1 ∧
      ∀ i, ‖(op (V x)-1)*(P i).starProjection‖ ≤ 2*((m:ℝ)^4)⁻¹ := by
  have pos : 0 ≤ ((m:ℝ)^8)⁻¹ := by positivity
  obtain ⟨Z,z,f,u⟩ := CompressedTests.choose s pos (TestCosts.letters q.big).1 st
  let π' := π.comp (old Γ P)
  have labels : Z.image π' = Y := (CompressedTests.image (π := π) f).trans eq
  have active : ShortNormal.Active (balls Z) π' (m^2) (e^10) :=
    ActiveLabels.active h z (labels.symm ▸ q.normal)
      (labels.symm ▸ q.short) q.length q.enough
  let ρ (i : I) := op.comp (test Γ P i)
  have miss (i : I) : ∃ y ∈ balls Z m, π' y ≠ 1 ∧ ‖ρ i y - 1‖ ≤ 1/100 :=
    witness z labels q (rank i) (V := test Γ P i) (by
      intro x hx y hy e
      change x ∈ balls Z m at hx
      change y ∈ balls Z m at hy
      rw [extension_set Z,Finset.mem_coe] at hx hy
      exact through (by positivity) (by positivity) f u agree i x hx y hy e)
  obtain ⟨y,hy,ne,close⟩ := SingleWitness.product
    (B := fun i => P i →L[ℝ] P i) ρ (fun i y => norm_op (test Γ P i y))
    (words z) active q.cost sz miss
  have le := TestCosts.loss (x := m) (by exact_mod_cast q.big)
  rw [extension_set Z,Finset.mem_coe] at hy
  refine ⟨_,lifts f hy,ne,fun i => ?_⟩
  have small := CompressedTests.cost (extend u hy i) (Y := test Γ P i y) (close i)
    (by positivity)
  rw [Nat.cast_pow] at small
  exact small.trans ((add_le_add le (le_refl _)).trans_eq (two_mul _).symm)
end Growth.AllProjections
end
@[expose] public noncomputable section
namespace Growth.AllProjections
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open scoped Pointwise Classical
open ActiveLabels CompressedTests TerminalModel SingleWitness
set_option maxHeartbeats 1250000
variable {G Γ E I : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset G}
    {P : I → Submodule ℝ E} {X : Finset Γ} {Y : Finset G}
    {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p H₀ a b c T D l k e L j : ℕ} {H α : ℝ}
def pieces (X : Finset Γ) (V : Γ →* Rot E) (d m : ℕ) : Set (Submodule ℝ E) :=
  {Q | 4*finrank ℝ Q ≤ d ∧ ∀ x ∈ X, commError Q.starProjection (V x) ≤ ((m:ℝ)^8)⁻¹}

theorem base (X : Finset Γ) (V : Γ →* Rot E) (d m : ℕ) :
    (⊥ : Submodule ℝ E) ∈ pieces X V d m := by
  refine ⟨by simp,fun x _ => ?_⟩
  have z : (⊥ : Submodule ℝ E).starProjection = 0 := by
    ext v
    exact Submodule.mem_bot ℝ |>.mp ((⊥ : Submodule ℝ E).starProjection_apply_mem v)
  rw [z,commError,zero_mul,mul_zero,sub_self,norm_zero]
  positivity

theorem single (h : Terminal S D l k e L j a c T H α)
    (s : Alphabet X) (eq : X.image π = Y) (q : Data S Y e L m b d r)
    (sz : finrank ℝ E+1 ≤ 2^r)
    (agree : ∀ g ∈ X^m, ∀ f ∈ X^m, π g = π f →
      ‖op (V g)-op (V f)‖ ≤ ((m:ℝ)^3)⁻¹) :
    ∃ x ∈ X^(m^2), π x ≠ 1 ∧
      ∀ Q ∈ pieces X V d m, ‖(op (V x)-1)*Q.starProjection‖ ≤ (m:ℝ)⁻¹ := by
  have mp := q.cost.pos
  have bot := base X V d m
  obtain ⟨g,l,u⟩ := BoundedCoordinates.list (pieces X V d m) ⟨_,bot⟩
    (by positivity : 0 < ((m:ℝ)^4)⁻¹) (TestCosts.letters q.big).2
  let P : Option (Fin (finrank ℝ E)) → Submodule ℝ E
    | none => ⊥
    | some i => g i
  have mem (i) : P i ∈ pieces X V d m := by
    cases i with
    | none => exact bot
    | some k => exact l k
  have size : Fintype.card (Option (Fin (finrank ℝ E))) ≤ 2^r := by simpa using sz
  obtain ⟨x,hx,nx,bound⟩ := family (P := P) h s eq q size agree
    (fun i => (mem i).1) (fun y hy i => (mem i).2 y hy)
  refine ⟨x,hx,nx,fun Q hQ => ?_⟩
  have op2 : ‖op (V x)-1‖ ≤ 2 := by
    have a : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1:Rot E)
    exact (norm_sub_le _ _).trans (by linarith [norm_op (V x)])
  refine (u _ le_rfl _ op2 (fun i => bound (some i)) Q hQ).trans ?_
  apply TestCosts.final_bound (by exact_mod_cast q.big)
  exact_mod_cast (show finrank ℝ E ≤ m from
    (Nat.le_succ _).trans (sz.trans (TestCosts.dimension q.cost)))
end Growth.AllProjections
end

/- Growth project. Calibrating the smaller packing window.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ProjectionScale
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
open PackingIndex SmallRate ShortProjections
set_option maxHeartbeats 910000
set_option exponentiation.threshold 25000000
variable {a b m n T C d r : ℕ} {x y z : ℝ}
structure Wide (a b T C : ℕ) : Prop where
  size : 100 ≤ C
  threshold : enough a b T ≤ C*log 2
  unit : 1 ≤ price a b * (C*log 2)

theorem choose (a b T : ℕ) : ∃ C : ℕ, Wide a b T C := by
  have p := price_pos a b
  have q : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C,h⟩ := exists_nat_ge (max 100 (max (enough a b T) (1/price a b)/log 2))
  obtain ⟨u,v⟩ := max_le_iff.mp h
  obtain ⟨w,z⟩ := max_le_iff.mp ((div_le_iff₀ q).mp v)
  exact ⟨C,by exact_mod_cast u,w,(div_le_iff₀' p).mp z⟩

def charge (a C : ℕ) : ℝ := (2*C:ℝ)*2^a

theorem positive (h : Wide a b T C) : 0 < charge a C := by
  have c : 0 < C := by have := h.size;omega
  unfold charge
  positivity

theorem ratio (ap : 0 < a) (p : 0 ≤ x) :
    (x^a)^((b:ℝ)/a) = x^b := by
  rw [← rpow_natCast_mul p,mul_div_cancel₀ _ (by positivity),rpow_natCast]

theorem index (est : Estimate a b T) (h : Wide a b T C)
    (high : charge a C*(T:ℝ)^a ≤ x) :
    ∃ n : ℕ, T ≤ n ∧ ⌊(x/charge a C)^((b:ℝ)/a)⌋₊ ≤ n^b ∧
      2*(C:ℝ)*(n:ℝ)^a ≤ x := by
  let y := x/charge a C
  have cp := positive h
  have yc : (T:ℝ)^a ≤ y := (le_div_iff₀' cp).mpr high
  have yp := (by positivity : (0:ℝ) ≤ (T:ℝ)^a).trans yc
  have lim : T^b ≤ ⌊y^((b:ℝ)/a)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow,← ratio est.fst (Nat.cast_nonneg T)]
    exact rpow_le_rpow (by positivity) yc (by positivity)
  obtain ⟨n,nt,lo,hi⟩ := PackingIndex.choose est.snd
    (by have := est.start;omega : 1 ≤ T) lim
  have u : (n:ℝ)^b ≤ 2^b*y^((b:ℝ)/a) := by
    have c : (n:ℝ)^b ≤ 2^b*↑⌊y^((b:ℝ)/a)⌋₊ := by exact_mod_cast hi
    exact c.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
  have e : (n:ℝ)^a ≤ 2^a*y := by
    apply le_of_pow_le_pow_left₀ est.snd.ne' (by positivity)
    have t := pow_le_pow_left₀ (by positivity) u a
    rw [mul_pow,← rpow_mul_natCast yp,div_mul_cancel₀ _ (by have := est.fst; positivity),
      rpow_natCast,← pow_mul,← pow_mul,mul_comm b,pow_mul,pow_mul] at t
    rw [mul_pow]
    exact t
  refine ⟨n,nt,lo,(mul_le_mul_of_nonneg_left e (by positivity)).trans_eq ?_⟩
  rw [← mul_assoc]
  exact mul_div_cancel₀ _ cp.ne'
end Growth.ProjectionScale
end
@[expose] public noncomputable section
namespace Growth.ProjectionScale
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
open PackingIndex SmallRate ShortProjections
set_option maxHeartbeats 910000
set_option exponentiation.threshold 25000000
variable {a b m n T C d r : ℕ} {x y z : ℝ}
def radius (C a n : ℕ) := 2^(C*n^a)

theorem log_eq (C a n : ℕ) :
    log (radius C a n) = (C*log 2)*(n:ℝ)^a := by
  rw [radius,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow]
  ring

theorem high (h : Wide a b T C) (np : 0 < n) :
    enough a b T ≤ log (radius C a n) := by
  rw [log_eq]
  exact h.threshold.trans (le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ) < 2)).le)
    (one_le_pow₀ (by exact_mod_cast np)))

theorem lengths (h : Wide a b T C) (np : 0 < n) (mp : 0 < m)
    (c : 2*(C:ℝ)*(n:ℝ)^a ≤ log m) :
    radius C a n*2^(n^a)+radius C a n*2^(n^a) ≤ m ∧
      (2^(n^a))^100 ≤ m ∧ radius C a n ≤ m := by
  have rp : 0 < radius C a n := by unfold radius; positivity
  have u : 0 ≤ (C:ℝ)*(n:ℝ)^a := by positivity
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have main : (radius C a n)^2 ≤ m := by
    rw [← Nat.cast_le (α := ℝ),← log_le_log_iff (by positivity) (by positivity),
      Nat.cast_pow,log_pow,log_eq]
    push_cast
    linarith only [c,mul_le_mul_of_nonneg_left l u]
  have t : 100*n^a ≤ C*n^a := Nat.mul_le_mul_right _ h.size
  have r := (Nat.le_self_pow (by decide : 2 ≠ 0) (radius C a n)).trans main
  refine ⟨?_,?_,r⟩
  · rw [← mul_add]
    rw [sq] at main
    refine le_trans (Nat.mul_le_mul_left (radius C a n) ?_) main
    rw [radius,← two_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by have := pow_pos np a; omega)
  · rw [← pow_mul,mul_comm _ 100]
    exact (Nat.pow_le_pow_right (by decide) t).trans r
end Growth.ProjectionScale
end
@[expose] public noncomputable section
namespace Growth.ProjectionScale
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
open PackingIndex SmallRate ShortProjections
set_option maxHeartbeats 910000
set_option exponentiation.threshold 25000000
variable {a b m n T C d r : ℕ} {x y z : ℝ}
theorem payment (est : Estimate a b T) (h : Wide a b T C) (np : 0 < n) :
    log (↑(2^(n^(b+a)):ℕ):ℝ) ≤ price a b*(log (radius C a n))^(power a b) := by
  have base : 1 ≤ (C:ℝ)*log 2 := by
    have c := (le_max_left (5:ℝ) (3200/epsilon a b)).trans
      ((le_max_right _ _).trans h.threshold)
    exact (by norm_num : (1:ℝ) ≤ 5).trans c
  have cost : 1 ≤ price a b*((C:ℝ)*log 2)^(power a b) := by
    apply h.unit.trans
    apply mul_le_mul_of_nonneg_left _ (price_pos a b).le
    exact (rpow_one _).ge.trans (rpow_le_rpow_of_exponent_le base ((by norm_num : (1:ℝ) ≤ 3).trans est.lo))
  have na : 0 < (n:ℝ) := by exact_mod_cast np
  have e : ((n:ℝ)^a)^(power a b) = (n:ℝ)^(b+a) := by
    rw [power,rpow_add (by positivity),rpow_one,ratio est.fst na.le,pow_add,mul_comm]
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,log_eq,
    Real.mul_rpow (by linarith only [base]) (pow_nonneg na.le _),e,← mul_assoc]
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right (l.trans cost) (by positivity))
end Growth.ProjectionScale
end

/- Growth project. Simultaneous small projections at an arbitrary sufficiently large word length.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OneWord
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
theorem count (est : Estimate a b T) (h : Terminal S D l k e L j a b T H α)
    (z : Wide a b T C) (s : Alphabet Y) (ne : gen Y ≠ ⊥)
    (norm : (gen Y).Normal) (sub : Y ⊆ S^L) (np : 0 < n)
    (room : ProjectionScale.radius C a n ≤ L) :
    2^(n^(b+a)) ≤ (Y^(ProjectionScale.radius C a n)).card := by
  have u := h.projects Y s ne norm sub _ (high z np)
    (room.trans (Nat.le_self_pow (by decide : 940000000 ≠ 0) _))
  have p : 0 < ((Y^(ProjectionScale.radius C a n)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow s.unit⟩)
  have yp : 1 ≤ (Y.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨_,s.unit⟩)
  have l := (payment est z np).trans_lt u
  have q := (log_lt_log_iff (by positivity)
      (div_pos p (by linarith only [yp]))).mp l
  exact (Nat.cast_le (α:=ℝ)).mp (q.le.trans (div_le_self p.le yp))

theorem data (est : Estimate a b T) (h : Terminal S D l k e L j a b T H α)
    (z : Wide a b T C) (s : Alphabet Y) (ne : gen Y ≠ ⊥)
    (norm : (gen Y).Normal) (sub : Y ⊆ S^w) (limit : w ≤ L)
    (inside : w*(2*e^10+m^2) ≤ L) (room : m ≤ L)
    (big : 4 ≤ m) (run : Cost m (e^10) r)
    (large : charge a C*(T:ℝ)^a ≤ log m) :
    ∃ d, ⌊(log m / charge a C)^((b:ℝ)/a)⌋₊ ≤ d ∧ Data S Y e L m w d r := by
  obtain ⟨n,nt,lo,hi⟩ := ProjectionScale.index est z large
  have np : 0 < n := by have := est.start;omega
  obtain ⟨i,j',t⟩ := lengths z np run.pos hi
  have c := count est h z s ne norm
    (sub.trans (pow_subset_pow_right h.mark.unit limit)) np (t.trans room)
  exact ⟨n^b,lo,norm,sub,limit,inside,big,run,
    ProjectionScale.radius C a n,2^(n^a),2^(n^(b+a)),est.pack n nt,by positivity,i,j',c⟩
end Growth.OneWord
end
@[expose] public noncomputable section
namespace Growth.OneWord
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
def span (d m : ℕ) := d+2+⌈8*log m⌉₊

theorem depth (big : 4 ≤ m) (lo : 2*t ≤ m) (slot : (2*span d m)^9 ≤ m) :
    ∃ r, d+1 ≤ 2^r ∧ Cost m t r := by
  let k := span d m
  let r := Nat.clog 2 k
  have l : k ≤ 2^r := Nat.le_pow_clog (by decide) _
  have u : 2^r ≤ 2*k := by
    have h : 1 < k := by unfold k span;omega
    have c : 0 < r := by
      apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      simpa using h
    have p := Nat.pow_lt_of_lt_clog (show r-1 < Nat.clog 2 k from Nat.sub_lt c (by decide))
    have e : 2^r = 2*2^(r-1) := by rw [← pow_succ',Nat.sub_add_cancel c]
    omega
  refine ⟨r,le_trans ?_ l,by omega,lo,(Nat.pow_le_pow_left u 9).trans slot,?_⟩
  · unfold k span
    omega
  have mp : 0 < m := by omega
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← log_le_log_iff (by positivity) (by positivity),
    Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  push_cast
  have v : 8*log m ≤ (2:ℝ)^r := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈8*log m⌉₊ ≤ k by unfold k span;omega).trans l
  have c : (1:ℝ)/2 ≤ log 2 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at a
    linarith
  linarith only [v,mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2^r)]
end Growth.OneWord
end
@[expose] public noncomputable section
namespace Growth.OneWord
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
theorem test (est : Estimate a b T) (h : Terminal S D l k e L j a b T H α)
    (z : Wide a b T C) (s : Alphabet X)
    (ne : gen (X.image π) ≠ ⊥) (norm : (gen (X.image π)).Normal)
    (sub : X.image π ⊆ S^w) (wp : 0 < w) (inside : w*m^10 ≤ L)
    (big : 4 ≤ m) (lo : 2*e^10 ≤ m)
    (slot : (2*span (finrank ℝ E) m)^9 ≤ m)
    (large : charge a C*(T:ℝ)^a ≤ log m)
    (agree : ∀ g ∈ X^m, ∀ f ∈ X^m, π g = π f →
      ‖op (V g)-op (V f)‖ ≤ ((m:ℝ)^3)⁻¹) :
    ∃ x ∈ X^(m^2), π x ≠ 1 ∧ ∀ Q : Submodule ℝ E,
      4*(finrank ℝ Q:ℝ) ≤ (log m / charge a C)^((b:ℝ)/a) →
      (∀ y ∈ X, commError Q.starProjection (V y) ≤ ((m:ℝ)^8)⁻¹) →
      ‖(op (V x)-1)*Q.starProjection‖ ≤ (m:ℝ)⁻¹ := by
  obtain ⟨r,sz,cost⟩ := depth big lo slot
  have mp := cost.pos
  have wl := (Nat.le_mul_of_pos_right w (pow_pos mp 10)).trans inside
  have ml := (Nat.le_self_pow (by decide : 10 ≠ 0) m).trans
    ((Nat.le_mul_of_pos_left _ wp).trans inside)
  have fit : w*(2*e^10+m^2) ≤ L := by
    apply le_trans _ inside
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_right mp (by decide : 3 ≤ 10))
    nlinarith only [big,lo,Nat.le_self_pow (by decide : 2 ≠ 0) m,
      Nat.mul_le_mul_right (m^2) big]
  obtain ⟨d,q,v⟩ := data est h z (alpha_image π s) ne norm sub wl fit ml big cost large
  obtain ⟨x,hx,nx,u⟩ := single h s rfl v sz agree
  refine ⟨x,hx,nx,?_⟩
  intro Q rank stable
  have i : 4*finrank ℝ Q ≤ ⌊(log m / charge a C)^((b:ℝ)/a)⌋₊ :=
    Nat.le_floor (by exact_mod_cast rank)
  exact u Q ⟨i.trans q,stable⟩
end Growth.OneWord
end

/- Growth project. Exact affine actions on labelled words, with bounds on the linear and affine errors.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LabelledMotion
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset
open scoped Classical Pointwise
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n m : ℕ} {S : Finset G}
set_option maxHeartbeats 940000
abbrev Word (G E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G × (E ≃ᵃⁱ[ℝ] E)

scoped instance action : MulAction (Word G E) E where
  smul g x := g.2 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def lab (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Word G E →* G := MonoidHom.fst _ _

def lin (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Word G E →* Rot E where
  toFun g := g.2.linearIsometryEquiv
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

def lift (g : G) (U : Rot E) (b : E) : Word G E :=
  ⟨g, AffineIsometryEquiv.mk' (fun z => b + U z) U (0:E)
    (by intro z; simp [add_comm])⟩

theorem act_lift (g : G) (U : Rot E) (b z : E) :
    lift g U b • z = b + U z := rfl

theorem lift_lin (g : G) (U : Rot E) (b : E) :
    lin G E (lift g U b) = U :=
  AffineIsometryEquiv.linearIsometryEquiv_mk' _ _ _ _

theorem lift_lab (g : G) (U : Rot E) (b : E) :
    lab G E (lift g U b) = g := rfl

theorem linear (g : Word G E) (x : E) :
    g • x = lin G E g x + g • (0:E) := by
  change g.2 x = g.2.linearIsometryEquiv x + g.2 0
  simpa only [vadd_eq_add,add_zero] using g.2.map_vadd (0:E) x

theorem lin_mul (u v : Rot E) (z : E) : (u*v) z = u (v z) := rfl

theorem lin_one (z : E) : (1 : Rot E) z = z := rfl

theorem iso (g : Word G E) (x y : E) :
    dist (g • x) (g • y) = dist x y := g.2.isometry.dist_eq x y

theorem neg (g : Word G E) :
    ‖g⁻¹ • (0:E)‖ = ‖g • (0:E)‖ := by
  rw [← dist_zero_right,← iso g,smul_inv_smul,dist_comm,dist_zero_right]

theorem norm_apply (g : Word G E) (z : E) :
    ‖g • z‖ ≤ ‖z‖ + ‖g • (0:E)‖ := by
  rw [linear g z]
  exact (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])
end Growth.LabelledMotion
end
@[expose] public noncomputable section
namespace Growth.LabelledMotion
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset
open scoped Classical Pointwise
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n m : ℕ} {S : Finset G}
set_option maxHeartbeats 940000
def words (A : Finset (Word G E)) (n : ℕ) : Set (Word G E) := ↑(A^n)

theorem mult {A : Finset (Word G E)} {x y : Word G E} (hx : x ∈ words A n)
    (hy : y ∈ words A m) : x*y ∈ words A (n+m) := by
  change x*y ∈ A^(n+m)
  rw [pow_add]
  exact mul_mem_mul hx hy

theorem image {A : Finset (Word G E)}
    (eq : A.image (lab G E) = S) : (A^n).image (lab G E) = S^n := by
  rw [← eq]
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    ext u
    simp only [mem_image,mem_mul]
    constructor
    · rintro ⟨x,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨_,ha,rfl⟩,_,⟨_,hb,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,b,hb,rfl⟩,map_mul ..⟩

theorem height {A : Finset (Word G E)} {C : ℝ} {x : Word G E}
    (short : ∀ g ∈ A, ‖g • (0:E)‖ ≤ C) (hx : x ∈ A^n) :
    ‖x • (0:E)‖ ≤ n*C := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    simp [hx]
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨g,hg,h,hh,rfl⟩ := mem_mul.mp hx
    rw [mul_smul,Nat.cast_succ,add_mul,one_mul]
    exact (norm_apply g _).trans (add_le_add (ih hh) (short g hg))
end Growth.LabelledMotion
end
@[expose] public noncomputable section
namespace Growth.PolarAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
abbrev Carrier := Word G V.Z.space
abbrev π₀ := lab G V.Z.space
abbrev U := lin G V.Z.space

def rot (x : G) (u : V.Z.space) := V.O.U x *ᵥ V.Z.out u

theorem compose (u v : V.Z.space) (hx : x ∈ P.dom^r) (hy : y ∈ P.dom^r) :
    len (actual V u (x*y) - actual V v x) =
      len (actual V u y - V.Z.out v) := by
  unfold actual
  rw [V.O.add (V.O.pad hx (by omega)) (V.O.pad hy (by omega)),
    (V.Z.valid_of_fixed (V.Z.out_fixed u)).2 x hx y hy,add_assoc,add_sub_add_left_eq_sub,
    ← mulVec_add,← mulVec_sub,V.O.isometry]

theorem compose_rot (u v : V.Z.space) (hx : x ∈ P.dom^r) (hy : y ∈ P.dom^r) :
    len (rot V (x*y) u - rot V x v) =
      len (rot V y u - V.Z.out v) := by
  unfold rot
  rw [(V.Z.valid_of_fixed (V.Z.out_fixed u)).2 x hx y hy,← mulVec_sub,V.O.isometry]

theorem act_unit (u : V.Z.space) : actual V u 1 = V.Z.out u := by
  unfold actual
  rw [V.O.zero,(V.Z.valid_of_fixed (V.Z.out_fixed u)).1,zero_add]

theorem rot_unit (u : V.Z.space) : rot V 1 u = V.Z.out u :=
  (V.Z.valid_of_fixed (V.Z.out_fixed u)).1

structure Controlled (R K η : ℝ) (g : Carrier V) : Prop where
  lab : π₀ V g ∈ P.dom
  size : ‖g • (0:V.Z.space)‖ ≤ C
  linear : ∀ z : V.Z.space,
    len (rot V (π₀ V g) z - V.Z.out (U V g z)) ≤ η*‖z‖
  affine : ∀ z : V.Z.space, ‖z‖ ≤ R →
    len (actual V z (π₀ V g) - V.Z.out (g • z)) ≤ K
end Growth.PolarAlphabet
end
@[expose] public noncomputable section
namespace Growth.PolarAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
theorem initial (p : 0 ≤ C) (k : 0 ≤ K) (e : 0 ≤ η) :
    Controlled V R K η 1 := by
  constructor
  · rw [map_one]
    exact W.unit
  · rwa [one_smul,norm_zero]
  · intro z
    rw [map_one,map_one,rot_unit,lin_one,sub_self,len_zero]
    positivity
  · intro z _
    rwa [map_one,one_smul,act_unit,sub_self,len_zero]

variable {V} {g : Carrier V}

theorem invert (h : Controlled V (R+C) K η g) :
    Controlled V R K η g⁻¹ := by
  have a := W.letter h.lab W.pos
  have b := inv_power W.inv a
  constructor
  · rw [map_inv]
    exact W.inv _ h.lab
  · rw [LabelledMotion.neg]
    exact h.size
  · intro z
    have d := compose_rot V z (U V g⁻¹ z) a b
    rw [mul_inv_cancel,rot_unit,len_comm] at d
    have le := h.linear (U V g⁻¹ z)
    rw [LinearIsometryEquiv.norm_map,← lin_mul,← map_mul,
      mul_inv_cancel,map_one,lin_one] at le
    rw [map_inv (π₀ V),← d]
    exact le
  · intro z hz
    have d := compose V z (g⁻¹ • z) a b
    rw [mul_inv_cancel,act_unit,len_comm] at d
    have le := h.affine (g⁻¹ • z) ((norm_apply _ _).trans
      (add_le_add hz (by rw [LabelledMotion.neg]; exact h.size)))
    rw [smul_inv_smul] at le
    rw [map_inv (π₀ V),← d]
    exact le
end Growth.PolarAlphabet
end
@[expose] public noncomputable section
namespace Growth.PolarAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
theorem polar_lift (p : 0 ≤ C) (step : ((M:ℝ)^24)⁻¹ + 2*((M:ℝ)^1600)⁻¹*(R+C) ≤ K)
    (e : 2*((M:ℝ)^1600)⁻¹ ≤ η) (hx : x ∈ P.dom) :
    ∃ g : Carrier V, π₀ V g = x ∧ Controlled V R K η g ∧ Controlled V R K η g⁻¹ := by
  have big : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by have := V.big;omega)
  have small : ((M:ℝ)^1600)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ big (by decide))
  obtain ⟨u,hu⟩ := polar _ (by positivity) small (V.Z.compress_norm x)
    (fun v => by simpa only [Nat.cast_one,one_mul] using
      compress_lower V.Z W.pos (W.letter hx (le_refl 1)) v)
  let g := lift x u (V.coord x)
  have ro : U V g = u := lift_lin _ _ _
  have lg : π₀ V g = x := rfl
  have h : Controlled V (R+C) K η g := by
    refine ⟨hx,?_,?_,?_⟩
    · unfold g
      rw [act_lift,map_zero,add_zero]
      exact V.coord_bound x hx
    · intro z
      have h₁ : len (V.O.U x *ᵥ V.Z.out z - V.Z.out (V.Z.compress x z)) ≤
          ((M:ℝ)^1600)⁻¹*‖z‖ := by
        rw [V.Z.out_compress]
        simpa only [Nat.cast_one,one_mul,V.Z.out_len] using
          V.Z.leak W.pos (W.letter hx (le_refl 1)) (V.Z.out_fixed z)
      have h₂ := (op u-V.Z.compress x).le_of_opNorm_le hu z
      rw [← V.Z.out_len] at h₂
      rw [lg,ro]
      unfold rot
      refine (len_chain _ (V.Z.out (V.Z.compress x z)) _).trans
        ((add_le_add h₁ ((len_comm _ _).le.trans h₂)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right e (norm_nonneg z)]
    · intro z hz
      have q := (op u-V.Z.compress x).le_of_opNorm_le hu z
      have w : len (V.Z.out (projected V z x) - V.Z.out (g • z)) ≤ ((M:ℝ)^1600)⁻¹*‖z‖ := by
        rw [← V.Z.out_len] at q
        unfold g projected
        rw [act_lift,len_comm]
        change len (V.Z.out (V.coord x)+V.Z.out (u z) -
          (V.Z.out (V.coord x)+V.Z.out (V.Z.compress x z))) ≤ _
        rw [add_sub_add_left_eq_sub]
        exact q
      rw [lg]
      refine (len_chain _ (V.Z.out (projected V z x)) _).trans
        ((add_le_add (compare V z hx) w).trans ?_)
      linarith only [step,mul_le_mul_of_nonneg_left hz
        (by positivity : 0 ≤ ((M:ℝ)^1600)⁻¹)]
  exact ⟨g,lg,⟨h.lab,h.size,h.linear,fun z hz => h.affine z
    (hz.trans (le_add_of_nonneg_right p))⟩,invert h⟩
end Growth.PolarAlphabet
end
@[expose] public noncomputable section
namespace Growth.PolarAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
theorem alphabet (p : 0 ≤ C) (k : 0 ≤ K)
    (step : ((M:ℝ)^24)⁻¹ + 2*((M:ℝ)^1600)⁻¹*(R+C) ≤ K)
    (e : 2*((M:ℝ)^1600)⁻¹ ≤ η) (s : Alphabet S) (sub : S ⊆ P.dom) :
    ∃ A : Finset (Carrier V), Alphabet A ∧ A.image (π₀ V) = S ∧
      ∀ g ∈ A, Controlled V R K η g := by
  have pick (x : G) : ∃ g : Carrier V, x ∈ S →
      π₀ V g = x ∧ Controlled V R K η g ∧ Controlled V R K η g⁻¹ := by
    by_cases hx : x ∈ S
    · obtain ⟨g,v⟩ := polar_lift (V := V) p step e (sub hx)
      exact ⟨g,fun _ => v⟩
    · exact ⟨1,fun w => (hx w).elim⟩
  choose f hf using pick
  let A := insert 1 ((S.image f) ∪ (S.image f)⁻¹)
  have desc {g : Carrier V} :
      g ∈ A ↔ g = 1 ∨ (∃ x ∈ S, f x = g) ∨ ∃ x ∈ S, (f x)⁻¹ = g := by
    simp only [A,mem_insert,mem_union,mem_image,Finset.mem_inv]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩
      exact ⟨_,hu,e⟩
    · rintro ⟨u,hu,e⟩
      exact ⟨_,⟨_,hu,rfl⟩,e⟩
  have src (g : Carrier V) (hg : g ∈ A) :
      π₀ V g ∈ S ∧ Controlled V R K η g := by
    rcases desc.mp hg with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨by rw [map_one];exact s.unit,initial V p k (le_trans (by positivity) e)⟩
    · exact ⟨by rw [(hf x hx).1];exact hx,(hf x hx).2.1⟩
    · exact ⟨by rw [map_inv,(hf x hx).1];exact s.inv _ hx,(hf x hx).2.2⟩
  refine ⟨A,⟨desc.mpr (.inl rfl),?_⟩,?_,fun g h => (src _ h).2⟩
  · intro g hg
    rw [desc]
    rcases desc.mp hg with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · simp
    · exact .inr (.inr ⟨_,hx,rfl⟩)
    · rw [inv_inv]
      exact .inr (.inl ⟨_,hx,rfl⟩)
  · ext y
    rw [mem_image]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (src g hg).1
    intro hy
    exact ⟨_,desc.mpr (.inr (.inl ⟨y,hy,rfl⟩)),(hf y hy).1⟩
end Growth.PolarAlphabet
end
@[expose] public noncomputable section
namespace Growth.MotionProducts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
open PolarAlphabet
variable {V} {A : Finset (Carrier V)} {g : Carrier V}
theorem label (h : ∀ g ∈ A, Controlled V R K η g) (hx : g ∈ A^n) :
    π₀ V g ∈ P.dom^n := by
  have sub : A.image (π₀ V) ⊆ P.dom := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (h x hx).lab
  apply pow_subset_pow_left sub
  rw [← LabelledMotion.image (n := n) (show A.image (π₀ V) = A.image (π₀ V) from rfl)]
  exact mem_image_of_mem _ hx

theorem rotations (h : ∀ g ∈ A, Controlled V R K η g)
    (room : n ≤ r) (hx : g ∈ A^n) (z : V.Z.space) :
    len (rot V (π₀ V g) z - V.Z.out (U V g z)) ≤ n*η*‖z‖ := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    rw [hx,map_one,map_one,lin_one,rot_unit,sub_self,len_zero]
    simp
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨x,hxx,y,hy,rfl⟩ := mem_mul.mp hx
    have c := h x hxx
    rw [map_mul,map_mul,lin_mul]
    apply (len_chain _ (rot V (π₀ V x) (U V y z)) _).trans
    rw [compose_rot V z _ (W.letter c.lab W.pos) (V.O.pad (label h hy) (by omega))]
    have l := c.linear (U V y z)
    rw [LinearIsometryEquiv.norm_map] at l
    push_cast
    linarith only [ih (by omega) hy,l]
end Growth.MotionProducts
end
@[expose] public noncomputable section
namespace Growth.MotionProducts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
open PolarAlphabet
variable {V} {A : Finset (Carrier V)} {g : Carrier V}
theorem affine (h : ∀ g ∈ A, Controlled V R K η g)
    (p : 0 ≤ C) (room : n ≤ r) (hx : g ∈ A^n)
    (z : V.Z.space) (hz : ‖z‖ + n*C ≤ R) :
    len (actual V z (π₀ V g) - V.Z.out (g • z)) ≤ n*K := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    rw [hx,map_one,one_smul,act_unit,sub_self,len_zero]
    simp
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨x,hxx,y,hy,rfl⟩ := mem_mul.mp hx
    have c := h x hxx
    rw [map_mul,mul_smul]
    apply (len_chain _ (actual V (y • z) (π₀ V x)) _).trans
    rw [compose V z _ (W.letter c.lab W.pos) (V.O.pad (label h hy) (by omega))]
    have le : ‖z‖ + (n:ℝ)*C ≤ R := by push_cast at hz;linarith
    have hyz := (norm_apply y z).trans ((add_le_add (le_refl _) (LabelledMotion.height
      (fun u hu => (h u hu).size) hy)).trans le)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega) hy le) (c.affine _ hyz)

theorem compare_images (u v : V.Z.space) (w : ι → ℝ)
    (a : len (w - V.Z.out u) ≤ K) (b : len (w - V.Z.out v) ≤ R) :
    dist u v ≤ K + R := by
  rw [dist_eq_norm,← V.Z.out_len]
  change len (V.Z.out u - V.Z.out v) ≤ _
  rw [len_comm] at a
  exact (len_chain _ w _).trans (add_le_add a b)
end Growth.MotionProducts
end
@[expose] public noncomputable section
namespace Growth.MotionProducts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations BGT.Spectral BGT.Walks
open LabelledMotion ShiftedCell
open Finset Matrix
open scoped Classical Pointwise LabelledMotion
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n m d L M : ℕ} {δ η C B R K : ℝ} {W : Window P ι r}
    {S : Finset G} {x y : G}
    (V : Frame W M d C δ)
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
open PolarAlphabet
variable {V} {A : Finset (Carrier V)} {g : Carrier V}
theorem agree (h : ∀ g ∈ A, Controlled V R K η g)
    (p : 0 ≤ C) (room : n ≤ r) (hx : g ∈ A^n)
    {g' : Carrier V} (hy : g' ∈ A^n) (eq : π₀ V g = π₀ V g')
    (z : V.Z.space) (hz : ‖z‖ + n*C ≤ R) :
    dist (g • z) (g' • z) ≤ 2*(n*K) := by
  rw [two_mul]
  have a := affine h p room hx z hz
  rw [eq] at a
  exact compare_images _ _ _ a (affine h p room hy z hz)

theorem agree_rot (h : ∀ g ∈ A, Controlled V R K η g)
    (p : 0 ≤ η) (room : n ≤ r) (hx : g ∈ A^n)
    {g' : Carrier V} (hy : g' ∈ A^n) (eq : π₀ V g = π₀ V g') :
    ‖op (U V g) - op (U V g')‖ ≤ 2*(n*η) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [two_mul,add_mul]
  change ‖U V g z - U V g' z‖ ≤ _
  rw [← dist_eq_norm]
  have a := rotations h room hx z
  rw [eq] at a
  exact compare_images _ _ _ a (rotations h room hy z)

theorem detect (h : ∀ g ∈ A, Controlled V R K η g)
    (test : V.Detect n) (room : n ≤ r) (hx : g ∈ A^n)
    (tiny : n*η ≤ 1/200) (ang : ‖op (U V g) - 1‖ ≤ 1/200) :
    π₀ V g = 1 := by
  apply test _ (label h hx)
  intro v hv
  obtain ⟨w,rfl⟩ := V.Z.out_onto v hv
  have ap := rotations h room hx w
  have c := (op (U V g) - 1).le_of_opNorm_le ang w
  rw [← V.Z.out_len] at c
  change len (V.Z.out (U V g w) - V.Z.out w) ≤ _ at c
  apply (len_chain _ (V.Z.out (U V g w)) _).trans
  rw [V.Z.out_len]
  exact (add_le_add ap c).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))

theorem small_jump (h : ∀ g ∈ A, Controlled V R K η g)
    (p : 0 ≤ C) (room : n ≤ r) (hx : g ∈ A^n)
    (z : V.Z.space) (hz : ‖z‖ + n*C ≤ R) :
    len (W.jump (V.F.v + V.Z.out z) (π₀ V g)) ≤
      n*K + ‖g • z - z‖ := by
  rw [shifted,← V.Z.out_len (g • z - z)]
  exact (len_chain _ (V.Z.out (g • z)) _).trans
    (add_le_add (affine h p room hx z hz) le_rfl)
end Growth.MotionProducts
end

/- Growth project. The affine word action, including separation and the original label map.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PolarPrecision
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Real
open scoped Classical Pointwise
variable {x : ℝ} {a b : ℕ} (p : 100 ≤ x)
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
include p

theorem shrink (h : a < b) : 100*(x^b)⁻¹ ≤ (x^a)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right p (pow_nonneg hp.le a)).trans
    ((pow_succ' x a).ge.trans (pow_le_pow_right₀ (by linarith) h))

theorem step :
    (x^(200*24))⁻¹ + 2*(x^(200*1600))⁻¹*(x^100+x*x+x) ≤ (x^4791)⁻¹ := by
  have hp : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have u : x^100 + x*x + x ≤ 3*x^100 := by
    rw [← sq]
    linarith only [le_self_pow₀ one (by decide : 100 ≠ 0),
      pow_le_pow_right₀ one (by decide : 2 ≤ 100)]
  have v : (x^(200*1600))⁻¹ * x^100 ≤ (x^4800)⁻¹ := by
    rw [mul_comm,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ one (by decide)
  rw [show 200*24=4800 by decide]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (x^(200*1600))⁻¹),
    v,shrink p (by decide : 4791 < 4800),show 0 ≤ (x^4800)⁻¹ by positivity]

theorem rotation : 2*(x^(200*1600))⁻¹ ≤ (x^319999)⁻¹ := by
  have hp : 0 < x := by linarith
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 100) (by positivity)).trans
    (shrink p (by decide))

theorem telescope (a : ℕ) : x * (x^(a+1))⁻¹ = (x^a)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
end Growth.PolarPrecision
end
@[expose] public noncomputable section
namespace Growth.PolarPrecision
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Finset Real
open scoped Classical Pointwise
variable {x : ℝ} {a b : ℕ} (p : 100 ≤ x)
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
include p

theorem separation : x*(x^319999)⁻¹ ≤ 1/200 := by
  have hp : 0 < x := by linarith
  rw [show 319999=319998+1 by decide,telescope p,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (show 200 ≤ x^2 by nlinarith only [p]).trans
    (pow_le_pow_right₀ (by linarith) (by decide))

theorem saving : x*(x^4791)⁻¹ + (x^4100)⁻¹ ≤ (x^4000)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [show 4791=4790+1 by decide,telescope p]
  linarith only [shrink p (by decide : 4000 < 4100),shrink p (by decide : 4000 < 4790),
    show 0 ≤ (x^4000)⁻¹ by positivity]

theorem linear : 2*(x*(x^319999)⁻¹) ≤ (x^319997)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [show 319999=319998+1 by decide,telescope p]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 100) (by positivity)).trans
    (shrink p (by decide))

theorem affine : 2*(x*(x^4791)⁻¹) ≤ (x^4789)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [show 4791=4790+1 by decide,telescope p]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 100) (by positivity)).trans
    (shrink p (by decide))
end Growth.PolarPrecision
end
@[expose] public noncomputable section
namespace Growth.SimultaneousAction
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
open LabelledMotion PolarAlphabet MotionProducts BGT.Gap.Power.Rotations
open scoped LabelledMotion
set_option maxHeartbeats 1200000
structure System (S : Finset G) (e L j : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Finset (Word G E)) : Prop where
  letters : Alphabet A
  image : A.image (lab G E) = S
  dim : Module.finrank ℝ E ≤ 2*j+4
  short : ∀ g ∈ A, ‖g • (0:E)‖ ≤ L
  detect : ∀ g ∈ A^L, ‖op (lin G E g) - 1‖ ≤ 1/200 → lab G E g = 1
  linear : ∀ g ∈ A^L, ∀ g' ∈ A^L, lab G E g = lab G E g' →
    ‖op (lin G E g) - op (lin G E g')‖ ≤ ((L:ℝ)^319997)⁻¹
  affine : ∀ g ∈ A^L, ∀ g' ∈ A^L, lab G E g = lab G E g' →
    ∀ z : E, ‖z‖ ≤ (L:ℝ)^100 → dist (g • z) (g' • z) ≤ ((L:ℝ)^4789)⁻¹
  separates : ∀ z : E, ‖z‖ ≤ (L:ℝ)^100 → ∀ x ∈ A^(L/2), lab G E x ≠ 1 →
    ∃ g ∈ A^(e^10), ((L:ℝ)^4100)⁻¹ < ‖(g*x*g⁻¹) • z-z‖

abbrev lifts (A : Finset (Carrier V)) :=
  ∀ g ∈ A, Controlled V ((L:ℝ)^100+L*(L:ℝ)) (((L:ℝ)^4791)⁻¹) (((L:ℝ)^319999)⁻¹) g

theorem pick (h : Strong S D m k e L j a b T H α)
    (o : Ratio.Overlap S r P) :
    ∃ A : Finset (Carrier V), Alphabet A ∧ A.image (π₀ V) = S ∧ lifts V A := by
  unfold lifts
  refine PolarAlphabet.alphabet V (by positivity) (by positivity) ?_ ?_ h.mark o.sub
  · rw [Nat.cast_pow,← pow_mul,← pow_mul]
    exact PolarPrecision.step h.params.cast
  · rw [Nat.cast_pow,← pow_mul]
    exact PolarPrecision.rotation h.params.cast
end Growth.SimultaneousAction
end
@[expose] public noncomputable section
namespace Growth.SimultaneousAction
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
open LabelledMotion PolarAlphabet MotionProducts BGT.Gap.Power.Rotations
open scoped LabelledMotion
set_option maxHeartbeats 1200000
theorem shift (h : Strong S D m k e L j a b T H α)
    (o : Ratio.Overlap S r P) (short : r ≤ L)
    (A : Finset (Carrier V)) (s : Alphabet A) (eq : A.image (π₀ V) = S) (c : lifts V A)
    (z : V.Z.space) (le : ‖z‖ ≤ (L:ℝ)^100)
    {x : Carrier V} (hx : x ∈ A^(L/2)) (ne : π₀ V x ≠ 1) :
    ∃ g ∈ A^(e^10), ((L:ℝ)^4100)⁻¹ < ‖(g*x*g⁻¹) • z-z‖ := by
  have p := h.params
  have sx : π₀ V x ∈ S^L := by
    rw [← LabelledMotion.image (n := L) eq]
    exact mem_image_of_mem _ (pow_subset_pow_right s.unit (by omega) hx)
  obtain ⟨y,hy,big⟩ := ShortConjugate.separates V h o short z le sx ne
  rw [← LabelledMotion.image (n := e^10) eq] at hy
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
  refine ⟨g,hg,?_⟩
  by_contra! tiny
  have inside : g*x*g⁻¹ ∈ A^L := by
    have l : e^10 + L/2 + e^10 ≤ L := by have := p.poly; omega
    exact mem_power_le s.unit (mem_power_le s.unit hg hx le_rfl) (inv_power s.inv hg) l
  have rlim : L ≤ L^999999997 := Nat.le_self_pow (by decide) _
  have t := small_jump c (Nat.cast_nonneg L) rlim inside z (add_le_add_left le _)
  rw [map_mul (π₀ V),map_mul (π₀ V),map_inv (π₀ V)] at t
  exact big.not_ge (t.trans ((add_le_add (le_refl _) tiny).trans
    (PolarPrecision.saving p.cast)))
end Growth.SimultaneousAction
end
@[expose] public noncomputable section
namespace Growth.SimultaneousAction
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
open LabelledMotion PolarAlphabet MotionProducts BGT.Gap.Power.Rotations
open scoped LabelledMotion
set_option maxHeartbeats 1200000
theorem produce (h : Strong S D m k e L j a b T H α)
    (o : Ratio.Overlap S r P) (short : r ≤ L) (test : V.Detect L) :
    ∃ A : Finset (Carrier V), System S e L j V.Z.space A := by
  obtain ⟨A,s,eq,c⟩ := pick V h o
  have p := h.params
  have rlim : L ≤ L^999999997 := Nat.le_self_pow (by decide) _
  refine ⟨A,s,eq,V.dim,fun g hg => (c g hg).size,?_,?_,?_,fun z l _ hx ne =>
    shift V h o short A s eq c z l hx ne⟩
  · exact fun _ hx => MotionProducts.detect c test rlim hx (PolarPrecision.separation p.cast)
  · intro g hg g' hg' same
    exact (agree_rot c (by positivity) rlim hg hg' same).trans (PolarPrecision.linear p.cast)
  · intro g hg g' hg' same z hz
    exact (agree c (Nat.cast_nonneg L) rlim hg hg' same z
      (add_le_add_left hz _)).trans (PolarPrecision.affine p.cast)

def HasSystem (S : Finset G) (e L j : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (A : Finset (Word G E)), System S e L j E A

theorem realize (h : Strong S D m k e L j a b T H α) :
    HasSystem S e L j := by
  obtain ⟨r,short,_,P,o,W,V,u⟩ := h.model
  obtain ⟨A,s⟩ := produce V h o short u
  exact ⟨V.Z.space,inferInstance,inferInstance,inferInstance,A,s⟩

open PackingIndex

def Example (a b T : ℕ) (α K : ℝ) :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (D m k e L j : ℕ) (H : ℝ),
    K ≤ log D ∧ Strong S D m k e L j a b T H α ∧ HasSystem S e L j

theorem examples {r : ℕ} (pilot : Growth.Uniform.Pilot r) (est : Estimate a b T)
    (lo : 4 ≤ α) (top : α ≤ 40000001/10^7) (bad : ¬∃ v, Good v α)
    (K : ℝ) : Example a b T α K := by
  obtain ⟨G,g,S,D,m,k,e,L,j,H,w,h⟩ := StrongModel.examples pilot est lo top bad K
  exact ⟨G,g,S,D,m,k,e,L,j,H,w,h,realize h⟩
end Growth.SimultaneousAction
end

/- Growth project. The necessary marked example, with all the tests on the same group.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ProjectionFailure
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open Filter OneWord
open MinimalVolume SimultaneousAction StrongModel
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
theorem eventual (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, C ≤ x^2 → 0 ≤ x →
      100 ≤ x ∧ B ≤ x ∧ x^4000 ≤ exp x := by
  have e := (Real.isLittleO_pow_exp_atTop (n := 4000)).bound
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨K,u⟩ := eventually_atTop.1 (e.and ((eventually_ge_atTop B).and (eventually_ge_atTop 100)))
  refine ⟨max 1 (K^2),le_max_left _ _,?_⟩
  intro x hx px
  have y : K ≤ x := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) px
    ((le_max_right _ _).trans hx)
  obtain ⟨v,b,c⟩ := u x y
  change ‖x^4000‖ ≤ 1*‖exp x‖ at v
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg px _),
    abs_of_pos (Real.exp_pos _),one_mul] at v
  exact ⟨c,b,v⟩

theorem scale {x : ℝ} (g : 100 ≤ x) : 1 ≤ x ∧ x ≤ x^400 ∧ 1 ≤ x^400 :=
  ⟨by linarith,le_self_pow₀ (by linarith) (by decide),one_le_pow₀ (by linarith)⟩

theorem fitting (g : 100 ≤ log m) (p : (log m)^4000 ≤ m)
    (low : (d:ℝ) ≤ (log m)^400) (q : (e:ℝ) ≤ (log m)^2) :
    4 ≤ m ∧ 2*e^10 ≤ m ∧ (2*OneWord.span d m)^9 ≤ m := by
  obtain ⟨u,v,w⟩ := scale g
  have f : 2*(OneWord.span d m:ℝ) ≤ (log m)^401 := by
    have z := Nat.ceil_lt_add_one
      (by linarith only [g] : 0 ≤ 8*log m)
    have j := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (log m)^400)
    unfold OneWord.span
    push_cast
    rw [pow_succ]
    linarith only [low,v,w,z,j]
  have m₁ : 4 ≤ m := by
    have hi := Real.log_le_self (Nat.cast_nonneg m)
    exact_mod_cast (show (4:ℝ) ≤ m by linarith only [hi,g])
  have m₂ : 2*e^10 ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply le_trans _ p
    calc
      _ ≤ log m * ((log m)^2)^10 := mul_le_mul (by linarith only [g])
        (pow_le_pow_left₀ (by positivity) q _) (by positivity) (by linarith only [g])
      _ ≤ _ := by
        rw [← pow_mul,← pow_succ']
        exact pow_le_pow_right₀ u (by decide)
  refine ⟨m₁,m₂,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ p
  refine (pow_le_pow_left₀ (by positivity) f _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ u (by decide)
end Growth.ProjectionFailure
end
@[expose] public noncomputable section
namespace Growth.ProjectionFailure
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open Filter OneWord
open MinimalVolume SimultaneousAction StrongModel
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
def coeff (a b C : ℕ) : ℝ := (4*(charge a C)^((b:ℝ)/a))⁻¹

theorem coeff_pos (w : Wide a b T C) : 0 < coeff a b C := by
  unfold coeff
  have := positive w
  positivity

theorem capacity (w : Wide a b T C) (rank : (d:ℝ) ≤ coeff a b C*(log m)^((b:ℝ)/a)) :
    4*(d:ℝ) ≤ (log m/charge a C)^((b:ℝ)/a) := by
  have p := positive w
  rw [Real.div_rpow (Real.log_natCast_nonneg _) p.le,le_div_iff₀ (by positivity)]
  unfold coeff at rank
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at rank
  linarith only [rank]

theorem exponent (h : Terminal S D l k e L j a b T H α) : (e:ℝ) ≤ log D := by
  have p := h.params
  have q : (1:ℝ)/2 ≤ log 2 := by
    have c := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at c
    linarith
  linarith only [p.low,p.logeq,Nat.cast_nonneg (α:=ℝ) e,
    mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) e)]
end Growth.ProjectionFailure
end
@[expose] public noncomputable section
namespace Growth.ProjectionFailure
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open Filter OneWord
open MinimalVolume SimultaneousAction StrongModel
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
def Available (S : Finset G) (D L a b : ℕ) (κ : ℝ) : Prop :=
  ∀ (Γ : Type) [Group Γ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (π : Γ →* G) (X : Finset Γ) (V : Γ →* Rot E) (w m : ℕ),
    Alphabet X → gen (X.image π) ≠ ⊥ → (gen (X.image π)).Normal → X.image π ⊆ S^w →
    0 < w → w*m^10 ≤ L → log D ≤ (log m)^2 → (finrank ℝ E:ℝ) ≤ (log D)^200 →
    (∀ g ∈ X^m, ∀ f ∈ X^m, π g = π f → ‖op (V g)-op (V f)‖ ≤ ((m:ℝ)^3)⁻¹) →
    ∃ x ∈ X^(m^2), π x ≠ 1 ∧ ∀ Q : Submodule ℝ E,
      (finrank ℝ Q:ℝ) ≤ κ*(log m)^((b:ℝ)/a) →
      (∀ y ∈ X, commError Q.starProjection (V y) ≤ ((m:ℝ)^8)⁻¹) →
      ‖(op (V x)-1)*Q.starProjection‖ ≤ (m:ℝ)⁻¹

theorem available (est : Estimate a b T) (z : Wide a b T C)
    (high : ∀ x : ℝ, log D ≤ x^2 → 0 ≤ x →
      100 ≤ x ∧ charge a C*(T:ℝ)^a ≤ x ∧ x^4000 ≤ exp x)
    (h : Terminal S D l k e L j a b T H α) :
    Available S D L a b (coeff a b C) := by
  intro Γ inst E grp ip fd π X V w m s ne norm sub wp inside low small agree
  obtain ⟨g,u,v⟩ := high _ low (Real.log_natCast_nonneg _)
  have mp : 0 < m := by
    by_contra! bad
    have e : m = 0 := by omega
    norm_num [e] at g
  rw [Real.exp_log (Nat.cast_pos.mpr mp)] at v
  have d := small.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) low 200)
  rw [← pow_mul,show 2*200=400 by decide] at d
  obtain ⟨big,lo,slot⟩ := fitting g v d ((exponent h).trans low)
  obtain ⟨x,hx,nx,f⟩ := OneWord.test est h z s ne norm sub wp inside big lo slot u agree
  exact ⟨x,hx,nx,fun Q ht => f Q (capacity z ht)⟩
end Growth.ProjectionFailure
end
@[expose] public noncomputable section
namespace Growth.ProjectionFailure
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Module
open Real (log exp log_pow log_pos log_le_log log_lt_log_iff log_le_log_iff)
open Filter OneWord
open MinimalVolume SimultaneousAction StrongModel
open scoped Pointwise Classical
open SmallRate PackingIndex ProjectionScale AllProjections TerminalModel SingleWitness
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
variable {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S Y : Finset G}
    {X : Finset Γ} {V : Γ →* Rot E} {π : Γ →* G}
    {n m d r R p t C a b w T D l k e L j : ℕ} {H α : ℝ}
def Obstruction (a b T : ℕ) (α κ M : ℝ) :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (D l k e L j : ℕ) (H : ℝ),
    M ≤ log D ∧ Strong S D l k e L j a b T H α ∧
    HasSystem S e L j ∧ Available S D L a b κ

theorem examples {u : ℕ} (pilot : Growth.Uniform.Pilot u) (est : Estimate a b T)
    (lo : 4 ≤ α) (top : α ≤ 40000001/10^7) (bad : ¬∃ v, Good v α) :
    ∃ κ, 0 < κ ∧ ∀ M : ℝ, Obstruction a b T α κ M := by
  obtain ⟨C,z⟩ := ProjectionScale.choose a b T
  obtain ⟨K,_,v⟩ := eventual (charge a C*(T:ℝ)^a)
  refine ⟨coeff a b C,coeff_pos z,fun M => ?_⟩
  obtain ⟨G,g,S,D,l,k,e,L,j,H,big,h,u⟩ :=
    SimultaneousAction.examples pilot est lo top bad (max K M)
  obtain ⟨left,right⟩ := max_le_iff.mp big
  exact ⟨G,g,S,D,l,k,e,L,j,H,right,h,u,available est z
    (fun x hx => v x (left.trans hx)) h.toTerminal⟩
end Growth.ProjectionFailure
end
