/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctCountingBlock
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctLocalChunkCell
public import PowerGap.SuccinctLocalProbes

/-! Squared normalized Hilbert–Schmidt norm of the mean of a finite family of orthogonal transformations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

def rotMean (a : Finset (Rot E)) := (a.card : ℝ)⁻¹ • ∑ X ∈ a, op X

def meanScore (a : Finset (Rot E)) := ‖frame (rotMean a)‖^2

omit [FiniteDimensional ℝ E] in
theorem small_rotMean (h : a.Nonempty) : ‖rotMean a‖ ≤ 1 := by
  rw [rotMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  have l := sum_le_sum (s := a) fun i _ => norm_op i
  rw [sum_const,nsmul_eq_mul,mul_one] at l
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans l) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne'))

theorem meanScore_nonneg (a : Finset (Rot E)) : 0 ≤ meanScore a := sq_nonneg _

theorem meanScore_le (h : a.Nonempty) : meanScore a ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (small_rotMean h)) 2).trans_eq (one_pow _)

omit [FiniteDimensional ℝ E] in
theorem mean_trace (a : Finset (Rot E)) : (𝔼 X ∈ a, tau (op X)) = tau (rotMean a) := by
  rw [rotMean,map_smul,map_sum,smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

omit [FiniteDimensional ℝ E] in
theorem mean_linear (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X * T)) = tau (M * rotMean a * T) := by
  rw [rotMean,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_adjoint (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X⁻¹ * T)) = tau (M * adjoint (rotMean a) * T) := by
  simp only [rotMean,map_smul,map_sum,adj_op_inv]
  rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_dot (a : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ a, ⟪point X,frame M⟫) = ⟪frame (rotMean a),frame M⟫ := by
  simpa only [point,frame_inner,adj_op_inv,one_mul] using mean_adjoint a 1 M

theorem mean_id (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rotMean a)⟫) = meanScore a := by
  rw [mean_dot,meanScore]
  exact real_inner_self_eq_norm_sq (frame (rotMean a))

theorem mean_initial [Nontrivial E] (h : a.Nonempty) (p : 0 ≤ ε)
    (s : ∀ X ∈ a, ε ≤ tau (op X)) : ε^2 ≤ meanScore a := by
  have q := le_expect h s
  rw [mean_trace] at q
  have j := inner_estimate (frame (rotMean a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact pow_le_pow_left₀ p (q.trans ((le_abs_self _).trans j)) _

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A cluster on a set of orthonormal columns forces a large score of the original mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


open TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem vec_rect_adjoint (X : F →L[ℝ] E) : ‖vec (adjoint X)‖ = ‖vec X‖ := by
  rw [← mat_vec X,← mat_swap,vec_mat,vec_mat]
  exact (commIsometry ℝ E F).norm_map _

theorem vec_restriction (L : F →ₗᵢ[ℝ] E) (X : E →L[ℝ] E) :
    ‖vec (X.comp L.toContinuousLinearMap)‖^2 ≤ ‖vec X‖^2 := by
  rw [← vec_rect_adjoint,adjoint_comp,← vec_rect_adjoint X]
  let e := stdOrthonormalBasis ℝ E
  rw [vec_norm e,vec_norm e]
  have h := (adjoint.norm_map L.toContinuousLinearMap).le.trans L.norm_toContinuousLinearMap_le
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (((adjoint L.toContinuousLinearMap).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h)) _

variable {I : Type} [Fintype I] {s : Finset I}
theorem score_columns [Nontrivial E] (L : F →ₗᵢ[ℝ] E) (b : OrthonormalBasis I ℝ F)
    (h : ∀ i ∈ s, 1/2 ≤ ‖rotMean D (L (b i))‖) :
    (s.card:ℝ) ≤ 4*(dR E*meanScore D) := by
  have f := vec_restriction L (rotMean D)
  rw [vec_norm b,vec_scale] at f
  have a := sum_le_sum (s := s) (fun i hi => pow_le_pow_left₀ (by norm_num) (h i hi) 2)
  rw [sum_const,nsmul_eq_mul] at a
  have z := a.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _)).trans f)
  unfold meanScore
  linarith only [z]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The mean of a family of unit vectors of small diameter has large norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


omit [FiniteDimensional ℝ E] in
theorem mean_column (ne : D.Nonempty) (unit : ‖x‖ = 1)
    (close : ∀ U ∈ D, ∀ V ∈ D, ‖U x-V x‖ ≤ 1/2) :
    1/2 ≤ ‖rotMean D x‖ := by
  obtain ⟨Y,y⟩ := ne
  have p : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨Y,y⟩
  have l : ‖rotMean D x-Y x‖ ≤ 1/2 := by
    have a := sum_le_sum (s := D) (fun U u => close U u Y y)
    have b := (norm_sum_le D (fun U : Rot E => U x-Y x)).trans a
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ] at b
    have c := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr p.le)
    rw [← mul_assoc,inv_mul_cancel₀ p.ne',one_mul,
      ← Real.norm_of_nonneg (inv_nonneg.mpr p.le),← norm_smul,smul_sub,
      smul_smul,inv_mul_cancel₀ p.ne',one_smul] at c
    simpa only [rotMean,smul_apply,_root_.sum_apply,op_apply] using c
  have h := norm_le_norm_sub_add (Y x) (rotMean D x)
  rw [Y.norm_map,unit,norm_sub_rev] at h
  linarith only [h,l]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Return to the original rotations on the union of selected axes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

theorem column_agreement
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (cell : Cluster (fun i => actionAt (axesIn N c i)) univ B₀ (1/2000+1/2000))
    (fit : 2*σ+1/1000 ≤ 1/2)
    {L T₀ : Rot P} (a : L ∈ B₀) (b : T₀ ∈ B₀)
    (s : Shadows P.subtypeₗᵢ U L σ) (t : Shadows P.subtypeₗᵢ V T₀ σ)
    {i : Spectrum.Axis P} (hi : i ∈ c.biUnion id) :
    ‖U (P.subtypeₗᵢ (angleBasis N i))-V (P.subtypeₗᵢ (angleBasis N i))‖ ≤ 1/2 := by
  obtain ⟨j,hj,ij⟩ := mem_biUnion.mp hi
  have u : angleBasis N i ∈ axesIn N c ⟨j,hj⟩ :=
    Submodule.subset_span ⟨⟨i,ij⟩,rfl⟩
  have v := action_column (sub _ a) (sub _ b)
    (cell ⟨j,hj⟩ (mem_univ _) L a T₀ b) u
  let x := angleBasis N i
  have k := three_distances (U (P.subtypeₗᵢ x)) (V (P.subtypeₗᵢ x))
    (P.subtypeₗᵢ (L x)) (P.subtypeₗᵢ (T₀ x))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at k
  have eq : ‖x‖ = 1 := (angleBasis N).orthonormal.norm_eq_one i
  refine k.trans ((add_le_add (add_le_add (s x) v) (t x)).trans ?_)
  change σ*‖x‖+(1/2000+1/2000)*‖x‖+σ*‖x‖ ≤ 1/2
  rw [eq]
  linarith only [fit]

theorem axes_count (f : Spectrum.Selection (angleValues N) g m c) :
    c.card*m ≤ (c.biUnion id).card := by
  rw [card_biUnion f.disjoint,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => (f.dims j hj).1

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Lift a separated cluster to the original rotations, preserving its cardinality and separating its phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]

theorem PlaneBounds.return_cluster (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (f : Spectrum.Selection (angleValues N) g m c)
    (fit : 2*σ+1/1000 ≤ 1/2) (ok : τ ≤ d) (ne : B₀.Nonempty)
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (lift : ∀ X ∈ B₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (sep : UDSeparated B₀ d)
    (cell : Cluster (fun i => actionAt (axesIn N c i)) univ B₀ (1/2000+1/2000)) :
    ∃ a ⊆ D, a.card = B₀.card ∧ a.Nonempty ∧
      (c.card:ℝ)*m ≤ 4*(dR E*meanScore a) ∧
      ∀ U ∈ a, ∀ V ∈ a, NearOn (U⁻¹*V) 1 (r+r) (3*η) → U = V := by
  choose R w h using fun X : B₀ => lift X.val X.property
  let s := (univ : Finset B₀).image R
  have inj : Function.Injective R := by
    intro X Y e
    have v := (h X).pullback (h Y) p.price (le_refl (0:ℝ)) (by rw [e,sub_self,norm_zero])
    have l := p.slack
    have n := p.price
    have m₀ := p.pos
    by_contra u
    exact (sep _ X.property _ Y.property (fun a => u (Subtype.ext a))).not_ge
      (v.trans (by linarith only [n,l,m₀,ok]))
  have eq : s.card = B₀.card := by
    rw [show s = univ.image R from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have se := card_pos.mp (show 0 < s.card by rw [eq]; exact ne.card_pos)
  refine ⟨s,?_,eq,se,?_,?_⟩
  · intro U u
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    exact w X
  · have a : (c.card:ℝ)*m ≤ ((c.biUnion id).card : ℝ) := by exact_mod_cast axes_count f
    refine a.trans (score_columns P.subtypeₗᵢ (angleBasis N) (fun i hi =>
      mean_column se (by rw [P.subtypeₗᵢ.norm_map,(angleBasis N).orthonormal.norm_eq_one]) ?_))
    intro U u V v
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    obtain ⟨Y,_,rfl⟩ := mem_image.mp v
    exact column_agreement sub cell fit X.property Y.property (h X) (h Y) hi
  intro U u V v z
  obtain ⟨X,_,rfl⟩ := mem_image.mp u
  obtain ⟨Y,_,rfl⟩ := mem_image.mp v
  have b := (p.aligned (w X) (w Y) (h X) (h Y) z).trans ok
  exact congrArg R (Subtype.ext (by_contra fun t => (sep _ X.property _ Y.property t).not_ge b))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The exact twisted pair test on two independent uniform letters. The middle rotation is chosen using the degree-two comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

def shifted (D : E →L[ℝ] E) (U Z : Rot E) := op Z * D * op U⁻¹

def squaredMean (a : Finset (Rot E)) := adjoint (rotMean a) * rotMean a

theorem shifted_dot (D : E →L[ℝ] E) (X Y U : Rot E) :
    ⟪point X, frame (shifted D U (X*U*Y⁻¹))⟫ = ⟪point Y,frame D⟫ := by
  rw [point,point,frame_inner,frame_inner,shifted,adj_op_inv,adj_op_inv,← mul_assoc,
    ← mul_assoc,← map_mul op,← mul_assoc,inv_mul_cancel_left,tau_comm,← mul_assoc,
    ← map_mul op,inv_mul_cancel_left]

theorem shifted_norm (D : E →L[ℝ] E) (U Z : Rot E) :
    ‖frame (shifted D U Z)‖ = ‖frame D‖ := by
  rw [shifted,frame_right,frame_left]

theorem mean_cross (a : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame (rotMean a),frame (shifted (rotMean a) U (X*U*Y⁻¹))⟫) =
      tau (squaredMean a * spun (squaredMean a) U) := by
  let D := rotMean a
  let L := D * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) =
      tau (adjoint D * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint D * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint D * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,spun,adj_op_inv,D,L,mul_assoc]

def pairTest (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(1+meanScore a)*(⟪point p.1,frame (rotMean a)⟫ + ⟪point p.2,frame (rotMean a)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U (p.1*U*p.2⁻¹))⟫

theorem mean_test (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, pairTest a U p) = 4*(1+meanScore a)*meanScore a - 2*meanScore a -
      2*tau (squaredMean a * spun (squaredMean a) U) := by
  rw [expect_product]
  simp only [pairTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_id,
    mean_cross]
  ring

theorem small_square (h : a.Nonempty) : ‖squaredMean a‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (small_rotMean h)).trans (small_rotMean h)

theorem square_adj (a : Finset (Rot E)) : adjoint (squaredMean a) = squaredMean a := by
  rw [squaredMean,transpose_mul,adjoint_adjoint]

theorem shifted_close (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε) :
    ‖frame (shifted D U X) - frame (shifted D U Z)‖ ≤ ε := by
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans p))

theorem shifted_error (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε)
    (k : ‖T‖ ≤ 1) :
    |⟪frame T, frame (shifted D U X)⟫ - ⟪frame T, frame (shifted D U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame T) (frame (shifted D U X)) (frame (shifted D U Z)),
    real_inner_comm]
  exact (inner_estimate _ ((frame_small T).trans k)).trans (shifted_close h U p)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Control of the rounded pair test by a square completion on each fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

def flatTest (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+meanScore a)*
    (⟪point X,frame (rotMean a)⟫ + ⟪point X,frame (shifted (rotMean a) U Z)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U Z)⟫

theorem round_pair (h : a.Nonempty) (p : 0 ≤ ε)
    (z : ‖op (X*U*Y⁻¹) - op Z‖ ≤ ε) :
    pairTest a U (X,Y) ≤ flatTest a U Z X + 6*ε := by
  have α := shifted_error (small_rotMean h) U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := shifted_error (small_rotMean h) U z (small_rotMean h)
  simp only [pairTest,flatTest]
  linarith only [(abs_le.mp β).1,mul_le_mul_of_nonneg_left (abs_le.mp α).2
    (show 0 ≤ 2*(1+meanScore a) by linarith only [meanScore_nonneg a]),
    mul_le_mul_of_nonneg_right (meanScore_le h) p]

theorem test_complete {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X Y Z : H) (r : ℝ) (n : ‖Y‖ = ‖Z‖) :
    2*r*(⟪X,Y⟫ + ⟪X,Z⟫) - 2*‖Y‖^2 - 2*⟪Y,Z⟫ ≤ r^2*‖X‖^2 := by
  have p := sq_nonneg ‖r • X - (Y+Z)‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← n] at p
  linarith only [p]

theorem flat_bound (a : Finset (Rot E)) (U Z : Rot E) (h : b.Nonempty) :
    (𝔼 X ∈ b, flatTest a U Z X) ≤ (1+meanScore a)^2*meanScore b := by
  simp only [flatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  exact test_complete _ _ _ _ (shifted_norm (rotMean a) U Z).symm

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A large fibre of a finite map retains essentially the mean of a bounded score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I J : Type} [DecidableEq J] {s : Finset I} {c : Finset J} {f : I → ℝ}
  {N G K : ℕ} {u : ℝ}

theorem small_fibre_bound (p : 0 ≤ u) (k : 0 < K)
    (bound : s.Nonempty → (𝔼 i ∈ s, f i) ≤ 10)
    (low : s.Nonempty → N ≤ K*s.card → (𝔼 i ∈ s, f i) ≤ u) :
    (∑ i ∈ s, f i) ≤ s.card*u + 10*N/K := by
  rw [← card_mul_expect]
  rcases s.eq_empty_or_nonempty with h|h
  · simp only [h,card_empty,Nat.cast_zero,zero_mul,zero_add]
    positivity
  by_cases t : N ≤ K*s.card
  · exact (mul_le_mul_of_nonneg_left (low h t) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left (bound h) (by positivity)).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [le_div_iff₀ (by exact_mod_cast k)]
  have x : (K:ℝ)*s.card ≤ N := by exact_mod_cast (not_le.mp t).le
  linarith only [x]

theorem heavy_fibre {g : I → J} (h : s.Nonempty) (into : ∀ x ∈ s, g x ∈ c)
    (k : 0 < K) (budget : c.card^2 ≤ G*s.card) (p : 0 ≤ u)
    (bound : ∀ y ∈ c, (s.filter (fun i => g i = y)).Nonempty →
      (𝔼 i ∈ s with g i = y, f i) ≤ 10)
    (hi : u+10*G/K < 𝔼 i ∈ s, f i) :
    ∃ y ∈ c, (s.filter (fun i => g i = y)).Nonempty ∧
      c.card ≤ K*(s.filter (fun i => g i = y)).card ∧
      u < 𝔼 i ∈ s with g i = y, f i := by
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound p k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have b : (c.card:ℝ)^2 ≤ G*s.card := by exact_mod_cast budget
  have r : (c.card:ℝ)*(10*c.card/K) ≤ s.card*(10*G/K) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)
  apply (not_lt_of_ge _ hi)
  exact le_of_mul_le_mul_left (w.trans (by rw [mul_add]; gcongr))
    (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! On a rounded product fibre the first coordinate is injective. Its exact cardinality enters the cost recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

omit [DecidableEq (Rot E)] in
theorem inverse_distance (X Y : Rot E) : separation X⁻¹ Y⁻¹ = separation X Y := by
  rw [← separation_left X,← separation_right Y,mul_inv_cancel,one_mul,mul_assoc,
    inv_mul_cancel,mul_one,separation_symm]

omit [DecidableEq (Rot E)] in
theorem round_injective (far : Apart a r) (fine : 2*δ ≤ r) (U Z : Rot E)
    (sub : s ⊆ a ×ˢ a) (close : ∀ p ∈ s, separation (p.1*U*p.2⁻¹) Z ≤ δ) :
    Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)) := by
  rintro ⟨X,Y⟩ p ⟨X',Y'⟩ q e
  change X = X' at e
  subst X'
  have l := close _ p
  have m := close _ q
  rw [separation_symm] at m
  have d := (separation_tri _ _ _).trans (add_le_add l m)
  change separation (X*U*Y⁻¹) (X*U*Y'⁻¹) ≤ δ+δ at d
  rw [separation_left,inverse_distance,← two_mul] at d
  have h := (mem_product.mp (sub p)).2
  have k := (mem_product.mp (sub q)).2
  exact Prod.ext rfl (by_contra fun ne => (far _ h _ k ne).not_ge (d.trans fine))

theorem fibre_mean (h : a.Nonempty) (p : 0 ≤ ε)
    (ne : s.Nonempty) (inj : Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)))
    (close : ∀ x ∈ s, ‖op (x.1*U*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ s, pairTest a U x) ≤ (1+meanScore a)^2*meanScore (s.image Prod.fst)+6*ε := by
  have q := flat_bound a U Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := s) (g := fun x => flatTest a U Z x.1+6*ε)
    (fun x e => round_pair h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

def bucket (a : Finset (Rot E)) (g : Rot E × Rot E → Rot E) (Z : Rot E) :=
  (a ×ˢ a).filter fun z => g z = Z

theorem bucket_data [Nontrivial E] (far : Apart a r) (fine : 2*δ ≤ r) (p : √(dR E)*δ ≤ ε)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤
      (1+meanScore a)^2*meanScore ((bucket a g Z).image Prod.fst) + 6*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have h := z x w
  have ep := (mul_nonneg (Real.sqrt_nonneg (dR E))
    ((norm_nonneg _).trans h)).trans p
  exact fibre_mean ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left (z i y) (Real.sqrt_nonneg _)).trans p))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! On a rich separated family one can increase the squared norm of the mean. Each step squares the loss in cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable [Nontrivial E] {G K : ℕ}

theorem bounded_bucket (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E)
    (ne : (bucket a g Z).Nonempty) :
    (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤ 10 := by
  have w : (1+meanScore a)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [meanScore_nonneg a])
      (show 1+meanScore a ≤ 2 by linarith only [meanScore_le h]) 2).trans
    norm_num
  have n := meanScore_le (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((bucket_data far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left n (sq_nonneg (1+meanScore a)),e])

theorem mean_ascent (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε) (start : 10*ε ≤ meanScore a)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε)
    (mix : tau (squaredMean a * spun (squaredMean a) U) ≤ (meanScore a)^2+ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      2*meanScore a*(1+meanScore a)-19*ε < (1+meanScore a)^2*meanScore b := by
  let y := 2*meanScore a*(1+meanScore a)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (meanScore a)]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, pairTest a U x := by
    rw [mean_test h]
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp
    (fun Z _ => bounded_bucket h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := bucket_data far fine p cl Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Choose a short middle word by testing the linear average on the Gram matrix of the mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : a.Nonempty) :
    ∃ U ∈ (relatives S R)^(2*q),
      tau (squaredMean a * spun (squaredMean a) U) ≤
        (meanScore a)^2+64*(dR Q+1)*(dR E)⁻¹ := by
  let := Ready.nontrivial p
  have y := (abs_le.mp (d.linear p (small_square h) (square_adj a) (small_square h))).2
  have f : tau (squaredMean a) = meanScore a := (frame_square _).symm
  rw [f,← sq,sub_le_iff_le_add',add_comm] at y
  obtain ⟨x,w,l⟩ := atom_witness y
  exact ⟨x.2,atom_word p d w,by simpa only [add_comm] using l⟩

theorem orbit_round (big : 6000001 ≤ t) {D : Finset (Rot E)}
    (one : 1 ∈ D) (sym : D⁻¹ = D) (v : LargeOrbit D t q j b c)
    (u : U ∈ D^(2*q)) (sub : a ⊆ b) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ fixedFine t := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, separation (x.1*U*x.2⁻¹) V ≤ fixedFine t := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net.covers
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,z⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A common polynomial tolerance absorbs the design error, the rounding error and the negligible fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem score_precision_at {e z u : ℕ} (fit : u+z < e) (big : 6000001 ≤ t) {d r : ℝ}
    (h : power t e ≤ d) (w : r ≤ power t u) :
    64*(r+1)*d⁻¹ ≤ invPower t z := by
  have p : 0 < d := (power_pos big _).trans_le h
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ p (power_pos big _),one_mul]
  have a : 64*(r+1) ≤ 128*power t u := by linarith only [w,power_one big u]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans h

theorem resolution_cost (big : 6000001 ≤ t) (j : ℕ) :
    power t 3000001*resolution t (j+1) ≤ invPower t 2121799 := by
  have a : resolution t (j+1) ≤ (tower t 4)⁻¹ :=
    (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _)).mpr
      (le_self_pow₀ (tower_one _ _) (by omega))
  refine (mul_le_mul_of_nonneg_left a (power_pos big _).le).trans ?_
  rw [invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul,power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem score_resolution (big : 6000001 ≤ t) (j : ℕ) (dim : finrank ℝ E ≤ t^3000001) :
    √(dR E)*resolution t (j+1) ≤ invPower t 2121799 := by
  have h : dR E ≤ power t 3000001 := by unfold dR power; exact_mod_cast dim
  have l : √(dR E) ≤ power t 3000001 := by
    apply le_of_sq_le_sq _ (power_pos big _).le
    rw [Real.sq_sqrt (dR_nonneg _)]
    exact h.trans (le_self_pow₀ (power_one big _) (by decide))
  exact (mul_le_mul_of_nonneg_right l (dyadic_pos _ _).le).trans (resolution_cost big j)

theorem ascent_pay (big : 6000001 ≤ t) (k : ℕ) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*invPower t 2121799 := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div, mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (inv_le_inv₀ (tower_pos t 4) (power_pos big _)).mpr
    (polynomial_le_tower big (by decide) 4 (by decide))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The odds for the squared norm increase by a factor of at least 1.999 in each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

theorem odds_gain {x y : ℝ} (h : 0 ≤ x) (p : 0 ≤ ε)
    (room : 320000*ε ≤ x*(1-x))
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) :
    15999*x < (8000+7999*x)*y := by
  by_contra! bad
  have q := mul_le_mul_of_nonneg_left bad (sq_nonneg (1+x))
  have r := mul_lt_mul_of_pos_left gain (show 0 < 8000+7999*x by linarith only [h])
  have w := mul_le_mul_of_nonneg_right room (show 0 ≤ 1+x by linarith only [h])
  linarith only [q,r,w,p,mul_nonneg h p ]

theorem odds_step {x y : ℝ} (h : 0 ≤ x) (k : x < 1) (p : y ≤ 1)
    (g : 15999*x < (8000+7999*x)*y) (o : l*(1-x) ≤ x) :
    x ≤ y ∧ (15999/8000)*l*(1-y) ≤ y := by
  have yp : 0 < 8000+7999*x := by linarith only [h]
  constructor
  · apply le_of_mul_le_mul_left _ yp
    linarith only [g,mul_le_mul_of_nonneg_left k.le h]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr k)
    linarith only [g,mul_le_mul_of_nonneg_right o (sub_nonneg.mpr p)]

theorem score_odds {x y : ℝ} (h : 0 ≤ x) (k : v < 1-x) (p : y ≤ 1)
    (e : 0 ≤ ε) (a : u ≤ x) (b : 0 ≤ v) (c : 320000*ε ≤ u*v)
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) (o : l*(1-x) ≤ x) :
    u ≤ y ∧ (15999/8000)*l*(1-y) ≤ y := by
  have i := odds_gain h e
    (c.trans (mul_le_mul a k.le b h)) gain
  have z := odds_step h (by linarith only [k,b]) p i o
  exact ⟨a.trans z.1,z.2⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
