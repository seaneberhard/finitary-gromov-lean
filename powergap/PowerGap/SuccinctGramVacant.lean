/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctGramTrace
public import PowerGap.SuccinctRemovalBudget
public import PowerGap.SuccinctTierRemoval
public import PowerGap.SuccinctWalshTags

/-! The product change of basis on the variables that are summed out is orthogonal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

def twinKernel (V : Rot E) (x y : I → D) : ℝ := ∏ i, ⟪V (b (x i)),b (y i)⟫

omit [FiniteDimensional ℝ E] in
theorem twin_delta (V : Rot E) (y z : I → D) :
    ∑ x, twinKernel b V x y * twinKernel b V x z = diag y z := by
  classical
  simp only [twinKernel,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ⟪V (b a),b (y i)⟫ * ⟪V (b a),b (z i)⟫),← diag_prod]
  refine prod_congr rfl fun i _ => ?_
  have h := (b.map V).sum_inner_mul_inner (b (y i)) (b (z i))
  rw [OrthonormalBasis.inner_eq_ite] at h
  exact (sum_congr rfl fun a _ => by
    rw [real_inner_comm _ (b (y i))]
    rfl).trans h

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_split (V : Rot E) (x y : (s → D) × ({k // k ∉ s} → D)) :
    twinKernel b V ((splitSet s D).symm x) ((splitSet s D).symm y) =
      twinKernel b V x.1 y.1 * twinKernel b V x.2 y.2 := by
  let e := splitSet s D
  have f (u) (k : s) : e.symm u k = u.1 k :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply u)) k
  have g (u) (k : {i // i ∉ s}) : e.symm u k = u.2 k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply u)) k
  change twinKernel b V (e.symm x) (e.symm y) = _
  unfold twinKernel
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  simp only [f,g]
  congr 2
  ext
  simp

omit [DecidableEq D] [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem twin_expand (V : Rot E) (x y : Twin s → D) :
    twinKernel b V x y =
      (twinKernel b V (twinEquiv s D x).1.1 (twinEquiv s D y).1.1 *
       twinKernel b V (twinEquiv s D x).1.2 (twinEquiv s D y).1.2) *
       ⟪V (b (twinEquiv s D x).2),b (twinEquiv s D y).2⟫ := by
  unfold twinKernel
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Orthogonal coordinates on a contracted factor disappear in a bilinear sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

def twinApply (V : Rot E) (x : I → D) := ∑ y, twinKernel b V x y • v y

def twinShift (V : Rot E) (x : I → D) := V.symm (twinApply b v V x)

omit [FiniteDimensional ℝ E] in
theorem twin_bilinear (V : Rot E) {H : Type} [AddCommGroup H] [Module ℝ H]
    (w : (I → D) → (I → D) → H) :
    ∑ x, ∑ y, ∑ z, (twinKernel b V x y * twinKernel b V x z) • w y z = ∑ y, w y y := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [← sum_smul,twin_delta,diag,ite_smul,one_smul,zero_smul]
  simp

omit [FiniteDimensional ℝ E] in
theorem twin_paired (V : Rot E) (w : (I → D) → E) (a : E) :
    ∑ x, ⟪twinApply b v V x,a⟫ • twinApply b w V x = ∑ y, ⟪v y,a⟫ • w y := by
  simp only [twinApply,sum_inner,real_inner_smul_left,sum_smul]
  simp only [smul_sum,smul_smul]
  have h := twin_bilinear b V (fun y z => ⟪v y,a⟫ • w z)
  simp only [smul_smul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring_nf

omit [FiniteDimensional ℝ E] in
theorem twinShift_norm (V : Rot E) :
    ∑ x, ‖twinShift b v V x‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [twinShift,V.symm.norm_map,← real_inner_self_eq_norm_sq,twinApply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  have h := twin_bilinear b V (fun y z => ⟪v y,v z⟫)
  simp only [smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by rw [real_inner_comm (v z)]; ring

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Scalar coordinates of the inverse simultaneous action on all slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

def turn (T : (I → D) → ℝ) (x : I → D) := ∑ y, twinKernel b V x y * T y

omit [FiniteDimensional ℝ E] in
theorem turn_dot (T U : (I → D) → ℝ) :
    ∑ x, turn b V T x * turn b V U x = ∑ y, T y * U y := by
  have m := twin_bilinear b V (fun y z => T y*U z)
  simp only [turn,sum_mul_sum,smul_eq_mul] at *
  refine Eq.trans ?_ m
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_energy (T : (I → D) → ℝ) : energy (turn b V T) = energy T := by
  simp only [energy,sq,turn_dot]

def rowTurn (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (u : Vacant s → D) :=
  ∑ y, twinKernel b V x y * layout s T y u

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem turn_layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) :
    layout s (turn b V T) x = turn b V (rowTurn b V s T x) := by
  funext u
  rw [layout,turn,turn,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [rowTurn,mul_sum,layout,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_pair (s : Finset I) (T : (I → D) → ℝ) (x y : s → D) :
    pair (layout s (turn b V T)) (layout s (turn b V T)) x y =
      ∑ u, ∑ v, (twinKernel b V x u*twinKernel b V y v) * pair (layout s T) (layout s T) u v := by
  rw [pair,turn_layout,turn_layout,turn_dot]
  simp only [rowTurn,pair,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use two copies of the selected slots to index a projected reduced matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def mirror (R : (I → D) → (I → D) → ℝ) (x : I ⊕ I → D) :=
  R (x ∘ Sum.inl) (x ∘ Sum.inr)

omit [DecidableEq D] in
theorem mirror_energy (R : (I → D) → (I → D) → ℝ) :
    energy (mirror R) = area R := by
  rw [← gram_area]
  exact energy_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ (fun _ => rfl)

def doubled (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :=
  mirror (pair (table q s T) (table q s T))

theorem purity_eq_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T = energy (doubled q s T) :=
  (mirror_energy _).symm

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorL (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inl i) a) ∘ Sum.inl = update (x ∘ Sum.inl) i a ∧
    (update x (.inl i) a) ∘ Sum.inr = x ∘ Sum.inr := by
  constructor
  · funext j; by_cases h : j=i <;> simp [h]
  funext j; simp

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorR (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inr i) a) ∘ Sum.inl = x ∘ Sum.inl ∧
    (update x (.inr i) a) ∘ Sum.inr = update (x ∘ Sum.inr) i a := by
  constructor
  · funext j; simp
  funext j; by_cases h : j=i <;> simp [h]

omit [DecidableEq D] in
theorem compress_area [Nonempty D] {e : Z ≃ (D × D) × (A × B)}
    {S : Z → ℝ} (G : A → B → ℝ)
    (z : ∀ x : Z, S x = G (e x).2.1 (e x).2.2 / Fintype.card D) :
    energy S = area G := by
  rw [energy,← e.symm.sum_comp]
  simp only [z,Equiv.apply_symm_apply,Fintype.sum_prod_type,div_pow,← sum_div,
    sum_const,card_univ,nsmul_eq_mul]
  unfold area energy
  field_simp
  rw [Fintype.card_prod,Nat.cast_mul,sq,mul_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The unscreened reduced matrix is equivariant and its screening is the doubled array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

def reduced (s : Finset I) (T : (I → D) → ℝ) := mirror (pair (layout s T) (layout s T))

theorem reduced_shadow (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    shadow q (reduced s T) = doubled q s T := by
  funext x
  simp only [shadow,doubled,reduced,mirror,pair,table,mask,Fintype.prod_sum_type,mul_sum]
  exact sum_congr rfl fun z _ => by simp only [Function.comp_apply]; ring

omit [FiniteDimensional ℝ E] in
theorem turn_reduced (s : Finset I) (T : (I → D) → ℝ) :
    turn b V (reduced s T) = reduced s (turn b V T) := by
  let e := Equiv.sumArrowEquivProdArrow (↥s) (↥s) D
  funext x
  rw [turn,← e.symm.sum_comp,Fintype.sum_prod_type,reduced,reduced,mirror,turn_pair]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have ea : (e.symm (u,v)) ∘ Sum.inl = u :=
    congrArg Prod.fst (e.apply_symm_apply (u,v))
  have eb : (e.symm (u,v)) ∘ Sum.inr = v :=
    congrArg Prod.snd (e.apply_symm_apply (u,v))
  have t (a c : s ⊕ s → D) : twinKernel b V a c =
      twinKernel b V (a ∘ Sum.inl) (c ∘ Sum.inl) *
      twinKernel b V (a ∘ Sum.inr) (c ∘ Sum.inr) := by
    rw [twinKernel,Fintype.prod_sum_type]
    rfl
  rw [t,mirror,ea,eb]

omit [DecidableEq D] in
theorem reduced_small {T : (I → D) → ℝ} (hq : energy T ≤ 1) (s : Finset I) :
    energy (reduced s T) ≤ 1 := by
  rw [reduced,mirror_energy]
  refine (mass_le _).trans ?_
  rw [area_layout]
  exact (_root_.sq_le (ep T) hq).trans hq

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The Gram map has Lipschitz constant two on the unit ball for the Frobenius norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}


theorem pair_distance (T : A → C → ℝ) (U : B → C → ℝ) :
    area (pair T U) ≤ area T * area U := by
  unfold area
  rw [sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (T i) (U j)

theorem mass_distance {T U : A → C → ℝ} (h : area T ≤ 1) (g : area U ≤ 1) :
    area (fun i j => pair T T i j - pair U U i j) ≤ 4*area (fun i j => T i j-U i j) := by
  let X := fun i j => T i j - U i j
  have e (i j) : pair T T i j - pair U U i j = pair T X i j + pair X U i j := by
    simp only [X,pair,mul_sub,sub_mul,sum_sub_distrib]
    ring
  have d : area (fun i j => pair T T i j - pair U U i j) ≤
      2*area (pair T X) + 2*area (pair X U) := by
    simp only [area,energy,mul_sum,← sum_add_distrib,e]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      by linarith only [sq_nonneg (pair T X i j - pair X U i j)]
  have a := (pair_distance T X).trans (mul_le_of_le_one_left (ap _) h)
  have b := (pair_distance X U).trans (mul_le_of_le_one_right (ap _) g)
  change _ ≤ 4*area X
  linarith only [a,b,d]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Displacement of the reduced matrix under the simultaneous action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

omit [FiniteDimensional ℝ E] in
theorem reduced_motion {T : (I → D) → ℝ} (norm : energy T ≤ 1) (s : Finset I) :
    energy (fun x => reduced s T x - turn b V (reduced s T) x) ≤
      4*energy (fun x => T x - turn b V T x) := by
  rw [turn_reduced]
  let R := layout s T
  let S := layout s (turn b V T)
  have g : (fun x => reduced s T x - reduced s (turn b V T) x) =
      mirror (fun i j => pair R R i j - pair S S i j) := rfl
  rw [g,mirror_energy,← area_layout s (fun x => T x - turn b V T x)]
  exact mass_distance (T := R) (U := S) ((area_layout _ _).le.trans norm)
    ((area_layout _ _).le.trans ((turn_energy _ _ _).le.trans norm))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Real arrays and Hilbert vectors have identical simultaneous displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (c : OrthonormalBasis (I → D) ℝ F)

def vector (T : (I → D) → ℝ) : F := ∑ x, T x • c x

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_at (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,c x⟫ = T x := by
  classical
  simp [vector,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_size (T : (I → D) → ℝ) :
    ‖vector c T‖^2 = energy T := by
  rw [← c.sum_sq_inner_left]
  simp only [vector_at,energy]

omit [FiniteDimensional ℝ E] in
theorem vector_turn (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,liftRot b c V (c x)⟫ = turn b V T x := by
  rw [lift_basis,← c.sum_inner_mul_inner,turn]
  exact sum_congr rfl fun y _ => by rw [vector_at,real_inner_comm,mono_entry,mul_comm]; rfl

omit [FiniteDimensional ℝ E] in
theorem vector_motion (T : (I → D) → ℝ) :
    ‖vector c T - liftRot b c V (vector c T)‖^2 = energy (fun x => T x - turn b V T x) := by
  rw [← (c.map (liftRot b c V)).sum_sq_inner_left,energy]
  refine sum_congr rfl fun x _ => ?_
  change ⟪vector c T - liftRot b c V (vector c T),liftRot b c V (c x)⟫^2 = _
  rw [inner_sub_left,LinearIsometryEquiv.inner_map_map,vector_at,vector_turn,sub_sq_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The projected covariance inequalities at a prescribed order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

def Tested (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (H : ℕ) (ε : ℝ) (T : (I → D) → ℝ) :=
  ∀ S : Finset I, S.card ≤ H → ∀ i : S,
    pureCut q S T ≤ 8*links b J K (.inl i) (doubled q S T) + ε

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Pair tests for a reduced tensor using the previous order of exclusion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem tier_tests [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 480960) (tower t 480840)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    Tested b J K q (t^u) (tower t 240100)⁻¹ T := by
  intro S g i
  let c := EuclideanSpace.basisFun (S ⊕ S → D) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(u+1) := by
    have ord : 2*t^u ≤ t^(u+1) := (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' _ _).symm.le
    rw [Fintype.card_sum,Fintype.card_coe]
    omega
  have d : ‖vector c (reduced S T)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives l U) :
      ‖vector c (reduced S T) - liftRot b c V (vector c (reduced S T))‖ ≤
      ε := by
    apply le_of_sq_le_sq _
      tier.pos
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (fix V v)
  have e := tier_removal c a tier size (.inl i) rank good captures _ d w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Repeating every column over two dummy indices with reciprocal dimension normalization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

theorem duplicate [Nonempty D] (e : Z ≃ (D × D) × B)
    (T : A → B → ℝ) (U : A → Z → ℝ)
    (h : ∀ a j k b, U a (e.symm ((j,k),b)) = T a b / Fintype.card D) :
    mass U = mass T := by
  suffices pair U U = pair T T by rw [mass,this,mass]
  funext x y
  rw [pair,pair,← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,h,div_mul_div_comm,← sum_div,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul]
  field_simp


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Internal contractions reduce to the purity of a compressed array by Cauchy–Schwarz. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [DecidableEq D] in
theorem within_trace (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T)) w =
      pair (shorten hi hj M T) T
        (twoFront D hi hj (w ∘ Sum.inl)).2 (w ∘ Sum.inr) := by
  simp only [traceAt,mirror,(mirrorL _ _ _).1,(mirrorL _ _ _).2,front_update hi hj,
    pair,shorten,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset A))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [DecidableEq D] in
theorem within_energy [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) :
    energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T))) =
      area (pair (shorten hi hj M T) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (twoFront D hi hj) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  exact compress_area (e := e) _ (fun w => congrArg (fun x : ℝ => x/Fintype.card D)
    (within_trace hi hj T M w))

theorem within_charge [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) :
    mass (shorten hi hj M (table q s T)) =
      pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) :=
  (duplicate (twoBack D hi hj) _ _ (fun x b a z => cut_shorten hi hj q T M x a b z)).symm

theorem within [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) (z : ℝ) :
    2*z*energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (doubled q s T)) ≤
      pureCut q s T + z^2*pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) := by
  let W := table q s T
  let G := shorten hi hj M W
  have g : area (pair G W) = area (pair W G) := by
    rw [pair_area,pair_area W G]
    simp only [mul_comm (pair (flip G) (flip G) _ _)]
  rw [doubled,within_energy hi hj,← within_charge hi hj,g]
  exact gram_amgm _ _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A cross pairing of the projected matrix is controlled by two smaller purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [DecidableEq D] in
theorem cross_sum (M : D → D → ℝ) (f g : D → A → ℝ) :
    (∑ a, ∑ b, M a b * ∑ z, f a z*g b z) =
      ∑ a, ∑ z, (∑ b, M a b*g b z) * f a z := by
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => by ring

set_option maxHeartbeats 800000 in
omit [Fintype I] [DecidableEq D] in
theorem mirror_cross (hi : i ∈ s) (hj : j ∈ s)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ)
    (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inr ⟨j,hj⟩) (mirror (pair T T)) w =
      pair (thread A M ∘ removeRow hj T) (removeRow hi T)
        (peel D hj (w ∘ Sum.inr)).2 (peel D hi (w ∘ Sum.inl)).2 := by
  have g {k : I} (e : k ∈ s) (x : s → D) (a : D) :
      update x ⟨k,e⟩ a = (peel D e).symm (a,(peel D e x).2) :=
    (peel D e).eq_symm_apply.mpr (peel_update e x a)
  simp only [traceAt,mirror,(mirrorR _ _ _).1,(mirrorL _ _ _).1,
    (mirrorR _ _ _).2,(mirrorL _ _ _).2,pair,Function.comp_apply,
    thread,LinearMap.coe_mk,AddHom.coe_mk,removeRow,Fintype.sum_prod_type]
  simp only [g]
  exact cross_sum M (fun a => T ((peel D hi).symm (a,(peel D hi (w ∘ Sum.inl)).2)))
    (fun b => T ((peel D hj).symm (b,(peel D hj (w ∘ Sum.inr)).2)))

theorem across [Nonempty D] (hi : i ∈ s) (hj : j ∈ s) (T : (I → D) → ℝ)
    (q : Finset D) (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*energy (compress M (Sum.inl ⟨i,hi⟩) (Sum.inr ⟨j,hj⟩) (doubled q s T)) ≤
      r*(pureCut q (s.erase j) T + pureCut q (s.erase i) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (peel D hi) (peel D hj)).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
  have w := cross_cost M p cost (removeRow hj (table q s T)) (removeRow hi (table q s T))
  refine le_trans ?_ (w.trans (mul_le_mul_of_nonneg_left
    (add_le_add (remove_cost hj q T) (remove_cost hi q T)) p.le))
  refine le_of_eq (congrArg (fun x : ℝ => 2*x) (compress_area (e := e) _ (fun w => ?_)))
  exact congrArg (fun x : ℝ => x/Fintype.card D) (mirror_cross hi hj (table q s T) M w)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Contract in the unselected coordinates and sum over every available partner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_update {i : Vacant s} (a : D) (x : s → D) (y : Vacant s → D) :
    (splitSet s D).symm (x,update y i a) =
      update ((splitSet s D).symm (x,y)) i.val a := by
  let z := (splitSet s D).symm (x,y)
  have e : splitSet s D z = (x,y) := (splitSet _ _).apply_symm_apply _
  apply (splitSet s D).injective
  rw [(splitSet _ _).apply_symm_apply]
  apply Prod.ext
  · funext h
    have ne : h.val ≠ i.val := fun u => i.prop (u ▸ h.prop)
    change x h = update z i.val a h.val
    rw [update_of_ne ne]
    exact (congrArg (fun p => p.1 h) e).symm
  funext h
  change update y i a h = update z i.val a h.val
  by_cases u : h=i
  · subst h; rw [update_self,update_self]
  rw [update_of_ne u,update_of_ne (show h.val ≠ i.val from fun w => u (Subtype.ext w))]
  exact (congrArg (fun p => p.2 h) e).symm

omit [Fintype I] in
theorem cut_compress (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (M : D → D → ℝ) (i j : Vacant s) :
    table q s (compress M i.val j.val T) = compress M i j ∘ table q s T := by
  funext x y
  simp only [table,layout,Function.comp_apply,compress,LinearMap.coe_mk,AddHom.coe_mk,
    traceAt,split_update,← mul_div_assoc,mul_sum,mul_left_comm]

theorem vacant_frame [Nonempty D] (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (i : Vacant s) (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    ∑ j ∈ univ.erase i, pureCut q s (compress M i.val j.val T) ≤
      (u+(Fintype.card I:ℝ)*r)^2*pureCut q s T := by
  let w := (univ : Finset (Vacant s)).erase i
  have k : w.card ≤ Fintype.card I := (card_le_univ _).trans (Fintype.card_subtype_le _)
  simp only [pureCut,cut_compress q s T M i]
  rw [← sum_attach (univ.erase i)]
  refine le_trans (frame_bound (Y := fun _ : ↥w => (Vacant s → D)) (fun j => compress M i j.val)
    (r := u+(w.card:ℝ)*r) (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp)) (fun v => ?_)
    (table q s T)) ?_
  · exact (sum_attach w (fun j => energy (compress M i j v))).trans_le
      (compress_bessel (notMem_erase i univ) M rp price cost v)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) rp)) 2) (mp _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
