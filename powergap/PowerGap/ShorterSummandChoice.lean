/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Cap
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.ShorterArcLabels
public import PowerGap.ShorterLocalLadder
public import PowerGap.ShorterLocalQuadratic
public import PowerGap.ShorterPlaneBounds
public import PowerGap.ShorterSummandPinches
public import PowerGap.SummandPolar

/-! A reflection has twice the commutator norm of the corresponding orthogonal projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem refl_def (P : Submodule ℝ E) :
    op P.reflection = P.starProjection+P.starProjection-1 := by
  ext x
  rw [op_apply,reflection_apply,sub_apply,add_apply,one_apply_eq_self,two_smul]

theorem refl_involution (P : Submodule ℝ E) :
    P.reflection * P.reflection = 1 := by
  exact eq_inv_iff_mul_eq_one.mp (show P.reflection = P.reflection⁻¹ from reflection_inv.symm)

theorem refl_commutes (h : P.starProjection*Q.starProjection = Q.starProjection*P.starProjection) :
    op P.reflection*op Q.reflection = op Q.reflection*op P.reflection := by
  rw [refl_def,refl_def]
  simp only [add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one,h]
  abel

theorem refl_disp (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    commError A P.reflection = 2*‖A*P.starProjection-P.starProjection*A‖ := by
  rw [commError,refl_def]
  have e : A*(P.starProjection+P.starProjection-1)-(P.starProjection+P.starProjection-1)*A =
      (2:ℝ) • (A*P.starProjection-P.starProjection*A) := by
    simp only [add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one,two_smul]
    abel
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]

theorem refl_fixed (h : A*op P.reflection = op P.reflection*A) :
    A*P.starProjection = P.starProjection*A := by
  have e := refl_disp P A
  rw [commError,h,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [e]))

theorem refl_estimate (small : commError P.starProjection U ≤ δ) :
    commError (op U) P.reflection ≤ 2*δ := by
  rw [refl_disp,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left small (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Correct simultaneously on a family of almost invariant summands using one polar factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable {I : Type} [DecidableEq I] {s : Finset I} {R : I → Submodule ℝ E}

theorem summand_correction
    (comm : ∀ i ∈ s, ∀ j ∈ s, (R i).starProjection*(R j).starProjection =
      (R j).starProjection*(R i).starProjection)
    (cut : ∀ i ∈ s, commError (R i).starProjection U ≤ δ)
    (nn : 0 ≤ δ) (small : s.card*(2*δ) ≤ 1/2) :
    ∃ V : Rot E, ‖op U-op V‖ ≤ 4*s.card*δ ∧
      ∀ i ∈ s, op V*(R i).starProjection = (R i).starProjection*op V := by
  let f := fun i => (R i).reflection
  obtain ⟨A,p,q,w,_⟩ := symmetrize_family (s := s) (R := f)
    (fun i _ => refl_involution (R i))
    (fun i a j b => refl_commutes (comm i a j b))
    (fun i a => refl_estimate (cut i a))
  have low (v : E) : (1-s.card*(2*δ))*‖v‖ ≤ ‖A v‖ := by
    have b := ((A-op U).le_opNorm v).trans (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    rw [sub_apply,op_apply,norm_sub_rev] at b
    have y := (norm_sub_norm_le _ _).trans b
    rw [U.norm_map] at y
    linarith only [y]
  obtain ⟨V,e,h⟩ := symmetric_polar A (by positivity) small (p.trans (norm_op U)) low
  refine ⟨V,?_,fun i a => h _ (proj_adj _) (refl_fixed (w i a))⟩
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ A _).trans
    ((add_le_add e q).trans_eq (by ring))

theorem axes_commute [Fintype I] (b : OrthonormalBasis I ℝ E) (s t : Finset I) :
    (axis b s).starProjection*(axis b t).starProjection =
      (axis b t).starProjection*(axis b s).starProjection := by
  refine basis_ext b fun i => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,axis_proj,axis_proj,map_smul,map_smul,
    axis_proj,axis_proj,smul_comm]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The subgroup preserving the chosen subspaces acts by orthogonal transformations on each one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

omit [FiniteDimensional ℝ E]
variable {I : Type} {R : I → Submodule ℝ E}

def actsInside (P : Submodule ℝ E) (U : Rot E) :=
  ∃ V : Rot P, Shadows P.subtypeₗᵢ U V 0

theorem acts_one (P : Submodule ℝ E) : actsInside P 1 := by
  refine ⟨1,fun v => ?_⟩
  change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
  simp

def actionAt (P : Submodule ℝ E) (U : Rot E) : Rot P :=
  if h : actsInside P U then Classical.choose h else 1

theorem actsInside.witness (h : actsInside P U) :
    Shadows P.subtypeₗᵢ U (actionAt P U) 0 := by
  rw [actionAt,dite_eq_left h]
  exact Classical.choose_spec h

theorem actsInside.eq (h : actsInside P U) (v : P) :
    U (v:E) = (actionAt P U v : E) := by
  have e := h.witness v
  rw [zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

def subspaceGroup (R : I → Submodule ℝ E) : Subgroup (Rot E) where
  carrier := {U | ∀ i, actsInside (R i) U}
  one_mem' := fun i => acts_one _
  mul_mem' := by
    intro U V h k i
    refine ⟨actionAt (R i) U * actionAt (R i) V,?_⟩
    have p := (h i).witness.mul (k i).witness
    rwa [add_zero] at p
  inv_mem' := by
    intro U h i
    exact ⟨_,(h i).witness.symm⟩

theorem actions_inside (R : I → Submodule ℝ E) :
    Actions (subspaceGroup R) (fun i => actionAt (R i)) := by
  constructor
  · intro i
    ext v
    exact ((acts_one (R i)).eq v).symm
  intro i U V h k
  have b : actsInside (R i) (U*V) := (subspaceGroup R).mul_mem h k i
  have c : actsInside (R i) U := h i
  have d : actsInside (R i) V := k i
  ext v
  change (actionAt (R i) (U*V) v : E) = (actionAt (R i) U (actionAt (R i) V v) : E)
  rw [← b.eq,← c.eq,← d.eq]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! All the restriction maps are nonexpansive, and agreement there bounds every column in the selected subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem acts_of_projection (h : op U*P.starProjection = P.starProjection*op U) :
    actsInside P U := by
  have z : commError P.starProjection U ≤ 0 := by
    rw [commError,h,sub_self,norm_zero]
  obtain ⟨V,v⟩ := plane_polar z (by norm_num)
  rw [mul_zero] at v
  exact ⟨V,v⟩

variable {I : Type} {R : I → Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem action_metric (i : I) (X : Rot E) (x : X ∈ subspaceGroup R)
    (Y : Rot E) (y : Y ∈ subspaceGroup R) :
    ud (actionAt (R i) X) (actionAt (R i) Y) ≤ ud X Y := by
  have a : actsInside (R i) X := x i
  have b : actsInside (R i) Y := y i
  have t := a.witness.pullback b.witness le_rfl (ud.nonneg X Y) le_rfl
  rw [mul_zero,zero_add] at t
  exact t

omit [FiniteDimensional ℝ E] in
theorem action_column (f : U ∈ subspaceGroup R) (h : V ∈ subspaceGroup R)
    {i : I} (b : ud (actionAt (R i) U) (actionAt (R i) V) ≤ ε) (u : x ∈ R i) :
    ‖U x-V x‖ ≤ ε*‖x‖ := by
  have k : actsInside (R i) U := f i
  have j : actsInside (R i) V := h i
  let z : R i := ⟨x,u⟩
  have t := ((op (actionAt (R i) U)-op (actionAt (R i) V)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rwa [sub_apply,op_apply,op_apply,← norm_coe,Submodule.coe_sub,← k.eq,← j.eq] at t

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The corrected orthogonal transformation preserves each chosen spectral summand exactly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
theorem cosine_comm_error (h : ce U V ≤ ε) : commError (cosOp U) V ≤ ε := by
  have a := (ce.op_eq U V).ge.trans h
  have b := (ce.op_eq U⁻¹ V).ge.trans ((ce.inv U V).le.trans h)
  rw [cosOp,commError_smul,abs_of_nonneg (by norm_num)]
  linarith only [commError_add a b]

variable {c : Finset (Finset (Spectrum.Axis E))}

def axesIn (Y : Rot E) (c : Finset (Finset (Spectrum.Axis E))) (i : c) : Submodule ℝ E :=
  axis (angleBasis Y) i.val

theorem axesIn_rank (Y : Rot E) (i : c) : finrank ℝ (axesIn Y c i) = i.val.card :=
  axis_rank _ _

theorem axesIn_correction (f : Spectrum.Selection (angleValues Y) g m c)
    (pos : 0 < g) (near : ce Y U ≤ ε)
    (fit : dR E^2 * (g⁻¹ * ε) ≤ δ)
    (small : c.card*(2*δ) ≤ 1/2) :
    ∃ V ∈ subspaceGroup (axesIn Y c), ‖op U-op V‖ ≤ 4*c.card*δ := by
  have h := cosine_comm_error near
  have nn : 0 ≤ ε := (ce.nonneg _ _).trans near
  have l (s) (hs : s ∈ c) : commError (axis (angleBasis Y) s).starProjection U ≤ δ := by
    have b := (angle_diag Y).cut (f.gaps _ hs) pos h
    rw [Fintype.card_fin] at b
    exact b.trans fit
  have p : 0 ≤ δ := (by unfold dR; positivity : 0 ≤ dR E^2*(g⁻¹*ε)).trans fit
  obtain ⟨V,v,w⟩ := summand_correction (R := axis (angleBasis Y))
    (fun _ _ _ _ => axes_commute _ _ _) l p small
  exact ⟨V,fun i => acts_of_projection (w _ i.property),v⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single phase cell of conjugates yields corrected letters preserving all selected summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable {L N : Rot P} {σ : ℝ}

theorem near_conjugates (w : NearOn ((turn W X)⁻¹*turn W Y) 1 r η) :
    NearOn ((W*(X⁻¹*Y))⁻¹*(X⁻¹*Y*W)) 1 r η := by
  have e : (W*(X⁻¹*Y))⁻¹*(X⁻¹*Y*W) = Y⁻¹*((turn W X)⁻¹*turn W Y)*Y := by
    unfold turn
    group
  rw [e]
  exact w.pull Y

theorem CommonPlane.exchange (p : CommonPlane D S P r η ε)
    (h : Shadows P.subtypeₗᵢ U L (2*ε)) (v : Shadows P.subtypeₗᵢ V N (2*ε))
    (inside : (V*U)⁻¹*(U*V) ∈ S)
    (align : NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η)) (nn : 0 ≤ ε) :
    ce N L ≤ 9*ε := by
  have s : Shadows P.subtypeₗᵢ ((V*U)⁻¹*(U*V)) ((N*L)⁻¹*(L*N))
      ((2*ε+2*ε)+(2*ε+2*ε)) := (v.mul h).symm.mul (h.mul v)
  have a := shadows_unit s (p.active _ inside align) (by positivity) nn
  rw [ud.unit_rel] at a
  exact a.trans_eq (by ring)

theorem CommonPlane.adjust (p : CommonPlane D S P r η ε)
    (u : U ∈ D) (v : Shadows P.subtypeₗᵢ V N (2*ε))
    (inside : (V*U)⁻¹*(U*V) ∈ S)
    (align : NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η)) (nn : 0 ≤ ε) (sm : ε < 1)
    {c : Finset (Finset (Spectrum.Axis P))} (f : Spectrum.Selection (angleValues N) g m c)
    (pos : 0 < g) (fit : dR P^2 * (g⁻¹ * (9*ε)) ≤ δ)
    (small : c.card*(2*δ) ≤ 1/2) (cost : 2*ε+4*c.card*δ ≤ σ) :
    ∃ X ∈ subspaceGroup (axesIn N c), Shadows P.subtypeₗᵢ U X σ := by
  obtain ⟨L,h⟩ := plane_polar (p.invariant U u) sm
  have e := p.exchange h v inside align nn
  obtain ⟨X,x,t⟩ := axesIn_correction f pos e fit small
  exact ⟨X,x,shadows_relax (shadows_update h t) cost⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Separate conjugacy cells by the representative and the residual phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : ℕ}

theorem ArcControl.cells (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (m : Mesh J (a₀.image (turn W)) b₀)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, (turn W U)⁻¹*turn W V ∈ C)
    (bound : ∀ U ∈ a₀, ∀ B : Finset a₀,
      (∀ V ∈ B, NearOn ((W*(U⁻¹*V.val))⁻¹*(U⁻¹*V.val*W)) 1 (r+r) (3*((2:ℝ)^l)⁻¹)) →
      B.card ≤ N) :
    a₀.card ≤ N * (2^((l+3)*2)*b₀.card) := by
  obtain ⟨f,w⟩ := m.assign
  let F := fun X : a₀ => f (turn W X.val)
  let R := fun X : a₀ => (F X)⁻¹*turn W X.val
  have v (X : a₀) := w _ (mem_image_of_mem (turn W) X.property)
  have h (X : a₀) (_ : X ∈ univ) : R X ∈ C := by
    have y : F X ∈ a₀.image (turn W) := m.subset (v X).1
    obtain ⟨U,b,e⟩ := mem_image.mp y
    unfold R
    rw [← e]
    exact c U b X.val X.property
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (v X).2)
  have z : (univ.image u ×ˢ b₀).card ≤ 2^((l+3)*2)*b₀.card := by
    rw [card_product]
    exact Nat.mul_le_mul_right _ cost
  rw [← Fintype.card_coe,← Finset.card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_left N z)
  let code := fun X : a₀ => (u X,F X)
  refine card_le_mul_card_image_of_maps_to (f := code)
    (fun X _ => (show code X ∈ (univ.image u ×ˢ b₀) from
      mem_product.mpr ⟨mem_image_of_mem u (mem_univ X),(v X).1⟩)) _ ?_
  intro j _
  let B := univ.filter (fun X => code X = j)
  rcases eq_empty_or_nonempty B with e|ne
  · exact le_trans (congrArg Finset.card e).le (by simp)
  obtain ⟨X,hX⟩ := ne
  refine bound X X.property B (fun Y hY => near_conjugates ?_)
  have e := (mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm
  have f' : F X = F Y := congrArg Prod.snd e
  have a := k X (mem_univ _) Y (mem_univ _) (congrArg Prod.fst e)
  unfold R at a
  rw [f',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A separated family in the original metric remains separated in operator norm after restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [Nontrivial E] [DecidableEq (Rot E)]
variable {σ τ d : ℝ} {L N : Rot P}
variable {I : Type} {A₀ : Finset I} {R : I → Rot E} {F₀ : I → Rot P}

theorem PlaneBounds.separate (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (h : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (far : 1 < separation U V) : d < ud L N := by
  by_contra! near
  have s : Shadows P.subtypeₗᵢ (U⁻¹*V) (L⁻¹*N) (σ+σ) := h.symm.mul v
  have z := p.price
  have a := p.radius
  rw [← ud.unit_rel] at near
  have q := shadows_on s (near.trans (le_add_of_nonneg_right a)) p.plane.codim
  exact far.not_ge (q.frame_close (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    (by simpa using p.large))

theorem PlaneBounds.injective [DecidableEq (Rot P)]
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (sh : ∀ i ∈ A₀, Shadows P.subtypeₗᵢ (R i) (F₀ i) σ)
    (far : ∀ i ∈ A₀, ∀ j ∈ A₀, i ≠ j → 1 < separation (R i) (R j)) :
    (A₀.image F₀).card = A₀.card ∧ UDSeparated (A₀.image F₀) d := by
  constructor
  · apply card_image_of_injOn
    intro i hi j hj e
    by_contra ne
    have x := p.separate (sh i hi) (sh j hj) (far i hi j hj ne)
    rw [e,ud,sub_self,norm_zero] at x
    exact x.not_ge p.radius
  intro X h Y k u
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp k
  exact p.separate (sh i hi) (sh j hj) (far i hi j hj (fun e => u (congrArg F₀ e)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Recording phases of original relative words bounds fine-scale packings in a small ball on the plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [Nontrivial E] [DecidableEq (Rot E)]
variable {σ τ d : ℝ} {L N : Rot P} {B₀ : Finset (Rot P)}

omit [Nontrivial E] in
theorem PlaneBounds.aligned (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (a : U ∈ D) (b : V ∈ D)
    (w : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : ud L N ≤ τ := by
  have k := p.plane.active _ (p.pair U a V b) near
  have z := p.price
  have s : Shadows P.subtypeₗᵢ (U⁻¹*V) (L⁻¹*N) (σ+σ) := w.symm.mul v
  have c := shadows_unit s k (by positivity) p.pos
  rw [ud.unit_rel] at c
  exact c.trans (le_trans (by linarith only [z]) p.slack)

theorem PlaneBounds.fine (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (lift : ∀ X ∈ B₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) :
    FineCells B₀ τ d (2^((l+3)*2)) := by
  intro F sub sep X x close
  choose R a w using fun Y : F => lift Y.val (sub Y.property)
  let Z : F := ⟨X,x⟩
  let f := fun Y : F => (R Z)⁻¹*R Y
  have c (Y : F) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ (a Z) _ (a Y)
  have h (Y : F) (_ : Y ∈ univ) : 1/100 < bias J (f Y) := by
    have s : Shadows P.subtypeₗᵢ (f Y) (X⁻¹*Y.val) (σ+σ) := (w Z).symm.mul (w Y)
    have pos := p.price
    have rad := p.radius
    apply shadows_high J s _ p.plane.codim (by positivity) p.large
    rw [ud.unit_rel,ud.symm]
    exact close _ Y.property
  obtain ⟨g,num,eq⟩ := p.arc.labels c h
  have inj : Set.InjOn g (univ : Finset F) := by
    intro Y hy W hw e
    have n := eq Y hy W hw e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    by_contra ne
    exact (sep _ Y.property _ W.property (fun t => ne (Subtype.ext t))).not_ge
      (p.aligned (a Y) (a W) (w Y) (w W) n)
  rwa [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Transferring the commutator estimate to all short words on the plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ : Finset (Rot P)} {σ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadows_word (a : ∀ X ∈ F₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (k : ℕ) (X : Rot P) (x : X ∈ F₀^k) :
    ∃ U ∈ D^k, Shadows P.subtypeₗᵢ U X (k*σ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    rw [x]
    refine ⟨1,by simp,?_⟩
    intro v
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    simp
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    obtain ⟨U,u,h⟩ := ih Y y
    obtain ⟨V,v,g⟩ := a Z z
    refine ⟨U*V,by rw [pow_succ]; exact mul_mem_mul u v,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.mul g

variable [Nontrivial E] {τ d : ℝ}

theorem PlaneBounds.gap (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (lift : ∀ X ∈ F₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) :
    CentralGap F₀ k d τ := by
  intro X x close Y y
  obtain ⟨U,u,w⟩ := lift _ x
  obtain ⟨V,v,t⟩ := lift _ y
  exact p.move u v w t close

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Passing to a symmetric alphabet and its corresponding original words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [DecidableEq (Rot E)] {T₀ : Finset (Rot E)}

def addInverses (C : Finset (Rot E)) := insert 1 (C ∪ C⁻¹)

omit [FiniteDimensional ℝ E] in
theorem addInverses_properties (C : Finset (Rot E)) :
    1 ∈ addInverses C ∧ (addInverses C)⁻¹ = addInverses C ∧ C ⊆ addInverses C := by
  refine ⟨mem_insert_self _ _,?_,fun X h => mem_insert_of_mem
    (mem_union.mpr (Or.inl h))⟩
  ext X
  simp only [addInverses,Finset.mem_inv,mem_insert,mem_union]
  constructor
  · rintro ⟨V,h,rfl⟩
    rcases h with rfl|v|⟨W,w,rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨V,v,rfl⟩)
    · rw [inv_inv]
      exact Or.inr (Or.inl w)
  rintro (rfl|v|⟨V,v,rfl⟩)
  · exact ⟨1,Or.inl rfl,inv_one⟩
  · exact ⟨X⁻¹,Or.inr (Or.inr ⟨X,v,rfl⟩),inv_inv _⟩
  exact ⟨V,Or.inr (Or.inl v),rfl⟩

omit [FiniteDimensional ℝ E] in
theorem addInverses_inside {H : Subgroup (Rot E)} (sub : ∀ X ∈ C, X ∈ H) :
    ∀ X ∈ addInverses C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with x|x
  · exact sub _ x
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp x
  exact H.inv_mem (sub _ v)

variable [DecidableEq (Rot P)] {C₀ : Finset (Rot P)}

omit [FiniteDimensional ℝ E] in
theorem addInverses_lift (one : 1 ∈ D) (sym : D⁻¹ = D) (nn : 0 ≤ δ)
    (a : ∀ X ∈ C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ) :
    ∀ X ∈ addInverses C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · refine ⟨1,one,fun v => ?_⟩
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  rcases mem_union.mp x with x|x
  · exact a _ x
  obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨U,u,h⟩ := a Y y
  have b := Finset.mem_inv.mpr (show ∃ V ∈ D, V⁻¹ = U⁻¹ from ⟨U,u,rfl⟩)
  rw [sym] at b
  exact ⟨U⁻¹,b,h.symm⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Joint bounds on fine packings and on commutators after passage to short products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {σ d τ : ℝ} {C₀ : Finset (Rot P)} {L : ℕ}

theorem PlaneBounds.restrictions
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (a : ∀ X ∈ C₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (e : τ ≤ η) (price : (l+3)*2 ≤ L) :
    CentralGap C₀ k d τ ∧ FineCells (C₀^k) η d (2^L) := by
  refine ⟨p.gap a,?_⟩
  intro T sub b X x small
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) price)
  apply p.fine a T sub _ X x small
  exact fun U u V v ne => e.trans_lt (b _ u _ v ne)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lifted_alphabet (one : 1 ∈ T) (sym : T⁻¹ = T) (nn : 0 ≤ ε)
    (a : ∀ X ∈ C₀, ∃ U ∈ T, Shadows P.subtypeₗᵢ U X ε)
    (inside : T^k ⊆ D) (length : (k:ℝ)*ε ≤ σ) :
    ∀ X ∈ (addInverses C₀)^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ := by
  intro X x
  obtain ⟨U,u,f⟩ := shadows_word (addInverses_lift one sym nn a) _ _ x
  exact ⟨U,inside u,shadows_relax f length⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Correct the letters of a single cell and lift the locally generated alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot P)] {ω ξ : ℝ} {B : Finset a₀}

set_option maxHeartbeats 700000 in
theorem PlaneBounds.alphabet
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (f : Spectrum.Selection (angleValues N) g m c)
    (pos : 0 < g) (sm : ε < 1) (fit : dR P^2 * (g⁻¹ * (9*ε)) ≤ ξ)
    (small : c.card*(2*ξ) ≤ 1/2) (cost : 2*ε+4*c.card*ξ ≤ ω)
    (nonneg : 0 ≤ ω) (le : ω ≤ σ) (len : (k:ℝ)*ω ≤ σ)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (incl : T ⊆ D) (inside : T^k ⊆ D)
    (y : W ∈ D) (v : Shadows P.subtypeₗᵢ W N (2*ε))
    (a : Apart a₀ 1) (sub : ∀ Y ∈ a₀, U⁻¹*Y ∈ T)
    (same : ∀ V ∈ B, NearOn ((W*(U⁻¹*V.val))⁻¹*(U⁻¹*V.val*W)) 1 (r+r) (3*η)) :
    ∃ F : Finset (Rot P), F.card = B.card ∧ (∀ X ∈ F, X ∈ subspaceGroup (axesIn N c)) ∧
      (∀ X ∈ (addInverses F)^k, ∃ Z ∈ D, Shadows P.subtypeₗᵢ Z X σ) ∧ UDSeparated F d := by
  let R := fun X : B => U⁻¹*X.val.val
  have u (X : B) : R X ∈ T := sub _ X.val.property
  choose A h s using fun X : B => p.plane.adjust (incl (u X)) v
    (p.bracket _ (incl (u X)) _ y) (same _ X.property) p.pos sm f pos fit small cost
  have far (X : B) (_ : X ∈ univ) (Y : B) (_ : Y ∈ univ) (ne : X ≠ Y) :
      1 < separation (R X) (R Y) := by
    rw [show R X = U⁻¹*X.val.val from rfl,show R Y = U⁻¹*Y.val.val from rfl,separation_left]
    exact a _ X.val.property _ Y.val.property (fun z => ne (Subtype.ext (Subtype.ext z)))
  obtain ⟨b,z⟩ := p.injective (fun X _ => shadows_relax (s X) le) far
  rw [card_univ,Fintype.card_coe] at b
  refine ⟨univ.image A,b,?_,lifted_alphabet one sym nonneg ?_ inside len,z⟩
  · intro X x
    obtain ⟨Y,_,rfl⟩ := mem_image.mp x
    exact h Y
  intro X x
  obtain ⟨Y,_,rfl⟩ := mem_image.mp x
  exact ⟨R Y,u Y,s Y⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Choose a fixed number of separated components for a light word on a common plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable {q : ℕ} {w ξ : ℝ}

theorem PlaneBounds.selection
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (y : W ∈ D) (light : Disc.Light k W) (sm : ε < 1)
    (small : dR E*(k*(2*ε)+k*(2*ε)) + (160:ℝ)*r ≤ ξ)
    (dim : (k:ℝ)*ξ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E < m*k)
    (pos : 0 < g) (size : dR E*g ≤ w) (mp : 0 < m)
    (many : 4*(160*r) + 8*q*m ≤ 3*finrank ℝ E) :
    ∃ N : Rot P, Shadows P.subtypeₗᵢ W N (2*ε) ∧
      ∃ c : Finset (Finset (Spectrum.Axis P)), c.card = q ∧
        Spectrum.Selection (angleValues N) g m c := by
  obtain ⟨N,s⟩ := plane_polar (p.plane.invariant _ y) sm
  have a : dR P ≤ dR E := Nat.cast_le.mpr P.finrank_le
  have b : dR Pᗮ ≤ 160*(r:ℝ) := by unfold dR; exact_mod_cast p.plane.codim
  have nn := p.pos
  have h := Spectrum.shadows_scattered s (by positivity) light
    ((add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) b).trans small) dim cost cover
  have z := p.plane.codim
  have x := P.finrank_add_finrank_orthogonal
  obtain ⟨c,e,f,_⟩ := h.chunks pos (by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right a pos.le).trans size) mp
    (s := univ) (q := q) (by intro i _ j hj; exact (hj (mem_univ j)).elim)
    (by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨N,s,c,e,f⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
