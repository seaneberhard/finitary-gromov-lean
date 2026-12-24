/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndArcRep
public import PowerGap.TightEndPowerSieve
public import PowerGap.TightEndSummandActions

/-! All the restriction maps are nonexpansive, and agreement there bounds every column in the selected subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The corrected orthogonal transformation preserves each chosen spectral summand exactly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single phase cell of conjugates yields corrected letters preserving all selected summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Separate conjugacy cells by the representative and the residual phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Choosing a large cell successively for several observations, without losing more than the product of the costs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Tight (s : Finset I) (R : I → Rot E) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ud (R i) (R j) ≤ ρ

def Shrink (s b : Finset I) (N : ℕ) : Prop :=
  b ⊆ s ∧ b.Nonempty ∧ s.card ≤ N*b.card

theorem Shrink.trans {f : Finset I} (h : Shrink s b N) (u : Shrink b f M) :
    Shrink s f (N*M) := by
  refine ⟨u.1.trans h.1,u.2.1,h.2.2.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ u.2.2

theorem Tight.sub (p : Tight s R ρ) (h : b ⊆ s) : Tight b R ρ :=
  fun i hi j hj => p i (h hi) j (h hj)

theorem shrink_cost [Finite I] (h : s.Nonempty) (p : 0 ≤ ρ)
    (u : cost s (fun i => op (R i)) ρ ≤ N) :
    ∃ b, Shrink s b N ∧ Tight b R ρ := by
  obtain ⟨f,small,eq⟩ := realization s (fun i => op (R i)) ρ
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (small.trans u))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx y hy
  exact close_in_cell p eq _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem shrink_many (h : s.Nonempty) {J : Type} [DecidableEq J] {t : Finset J}
    (Y : J → I → Rot E)
    (cut : ∀ j ∈ t, ∀ v ⊆ s, v.Nonempty → ∃ b, Shrink v b N ∧ Tight b (Y j) ρ) :
    ∃ b, Shrink s b (N^t.card) ∧ ∀ j ∈ t, Tight b (Y j) ρ := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨s,⟨Subset.rfl,h,by simp⟩,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨b,small,u⟩ := ih (fun k hk => cut k (mem_insert_of_mem hk))
    obtain ⟨a,sh,w⟩ := cut j (mem_insert_self _ _) b small.1 small.2.1
    rw [card_insert_of_notMem hj,pow_succ]
    refine ⟨a,small.trans sh,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|m
    · exact w
    exact (u k m).sub sh.1

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A maximal operator packing and a largest cell for any finite collection of records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


variable {I J : Type} {s : Finset I} {c : Finset J}

def UDSeparated (D : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ud U V

def UDMesh (D K : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∃ V ∈ K, ud U V ≤ δ

theorem ud.net (D : Finset (Rot E)) (pos : 0 ≤ δ) :
    ∃ K ⊆ D, UDSeparated K δ ∧ UDMesh D K δ :=
  net_exists D (fun U => op U) pos

theorem large_record (ne : s.Nonempty) {p : I → J → Prop}
    (test : ∀ i ∈ s, ∃ z ∈ c, p i z) :
    ∃ b, Shrink s b c.card ∧ ∃ z ∈ c, ∀ i ∈ b, p i z := by
  have : Nonempty J := by obtain ⟨i,h⟩ := ne; obtain ⟨z,_⟩ := test _ h; exact ⟨z⟩
  choose! f into ok using test
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (ne.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,f i,into _ hi,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr into)))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact ok _ (mem_filter.mp hx).1

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A separated family in the original metric remains separated in operator norm after restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A fine operator packing gives a coarse packing as soon as each coarse cell has few fine records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

def FineCells (C : Finset (Rot E)) (ε δ : ℝ) (N : ℕ) :=
  ∀ A ⊆ C, UDSeparated A ε → ∀ X ∈ A, (∀ Y ∈ A, ud Y X ≤ δ+δ) → A.card ≤ N

omit [DecidableEq (Rot E)] in
theorem FineCells.bridge (pay : FineCells C ε δ N) (pos : 0 ≤ δ)
    (ne : S.Nonempty) (sub : S ⊆ C) (sep : UDSeparated S ε) :
    ∃ A ⊆ S, UDSeparated A δ ∧ S.card ≤ A.card*N := by
  obtain ⟨A,a,g,h⟩ := ud.net S pos
  refine ⟨A,a,g,?_⟩
  obtain ⟨T,w,X,_,v⟩ := large_record ne (p := fun i j => ud i j ≤ δ) h
  refine w.2.2.trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨Y,y⟩ := w.2.1
  apply pay _ (w.1.trans sub) (fun _ u _ d e => sep _ (w.1 u) _ (w.1 d) e) _ y
  intro Z z
  exact (ud.tri _ X _).trans (add_le_add (v _ z) ((ud.symm _ _).trans_le (v _ y)))

omit [DecidableEq (Rot E)] in
theorem FineCells.raise (pay : FineCells C ε δ (2^N)) (pos : 0 ≤ δ)
    (inside : S ⊆ C) (sep : UDSeparated S ε)
    (big : 4 ≤ m) (base : N ≤ l) (many : 2^(m*l) < S.card) :
    ∃ A ⊆ S, UDSeparated A δ ∧ 2^(m/2*l) ≤ A.card := by
  obtain ⟨A,a,g,h⟩ := pay.bridge pos (card_pos.mp ((by positivity : 0 < 2^(m*l)).trans many))
    inside sep
  refine ⟨A,a,g,Nat.le_of_mul_le_mul_right (le_trans ?_ (many.le.trans h)) (by positivity)⟩
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_right l (by omega : m/2+1 ≤ m)
  rw [Nat.add_mul,one_mul] at t
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Recording phases of original relative words bounds fine-scale packings in a small ball on the plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Two commutator identities in the bi-invariant operator metric. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.move (U V : Rot E) : ud (U*V*U⁻¹) V = ce U V := by
  rw [← ud.right U,mul_assoc (U*V),inv_mul_cancel,mul_one,ce]

theorem ce.conj (U V W : Rot E) :
    ce (U*V*U⁻¹) W = ce V (U⁻¹*W*U) := by
  rw [ce,← ud.left U⁻¹,← ud.right U,
    show U⁻¹*(U*V*U⁻¹*W)*U = V*(U⁻¹*W*U) by group,
    show U⁻¹*(W*(U*V*U⁻¹))*U = U⁻¹*W*U*V by group,ce]

theorem ce.bracket_mul (U V W Z : Rot E) :
    ce ⁅U*V,W⁆ Z ≤ ce ⁅U,W⁆ Z + ce ⁅V,W⁆ (U⁻¹*Z*U) := by
  rw [show ⁅U*V,W⁆ = U*⁅V,W⁆*U⁻¹*⁅U,W⁆ by simp only [commutatorElement_def]; group,
    ← ce.conj,add_comm]
  apply ce.mul

theorem ud.bracket_shift (U X Y : Rot E) : ud ⁅U*X,Y⁆ ⁅X,Y⁆ = ce U (X*Y*X⁻¹) := by
  rw [← ud.right Y,← ce.move]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ce.nested (U X Y : Rot E) :
    ce U ⁅X,Y⁆ ≤ ce ⁅U,X⁆ (X*(U*Y*U⁻¹)*X⁻¹) + ce ⁅U,Y⁆ (Y*X*Y⁻¹) := by
  have k := ud.bracket_shift ⁅U,X⁆ X (U*Y*U⁻¹)
  rw [show ⁅⁅U,X⁆*X,U*Y*U⁻¹⁆ = U*⁅X,Y⁆*U⁻¹ by simp only [commutatorElement_def]; group] at k
  have l := ud.bracket_shift ⁅U,Y⁆ Y X
  rw [show ⁅⁅U,Y⁆*Y,X⁆ = ⁅X,U*Y*U⁻¹⁆⁻¹ by simp only [commutatorElement_def]; group,
    show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ud.inv] at l
  rw [← ce.move U ⁅X,Y⁆,← k,← l]
  apply ud.tri

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A bound on individual conjugated commutators extends linearly to a word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.swap (X Y Z : Rot E) : ce ⁅Y,X⁆ Z = ce ⁅X,Y⁆ Z := by
  rw [show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ce.inv]

theorem ce.bracket_word {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (h : U ∈ K^n) (b : ∀ P ∈ K^n, ∀ W ∈ K, ce ⁅W,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅U,V⁆ Z ≤ (n:ℝ)*η := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    simp [h,ce,ud,commutatorElement_def]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨P,p,W,w,rfl⟩ := mem_mul.mp h
    have sub := pow_subset_pow_right one (Nat.le_succ n)
    refine (ce.bracket_mul _ _ _ _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih p (fun A a => b A (sub a))) (b P (sub p) W w)

theorem ce.bracket_pair {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (x : X ∈ K^n) (y : Y ∈ K^n)
    (b : ∀ P ∈ K^(n+n), ∀ U ∈ K, ∀ V ∈ K, ce ⁅U,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅X,Y⁆ Z ≤ (n:ℝ)*((n:ℝ)*η) := by
  apply ce.bracket_word one x
  intro P p U u
  rw [ce.swap]
  apply ce.bracket_word one y
  intro Q q V v
  rw [ce.swap,show Q⁻¹*(P⁻¹*Z*P)*Q = (P*Q)⁻¹*Z*(P*Q) by group]
  exact b _ (by rw [pow_add];exact mul_mem_mul p q) U u V v

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Passing from central commutators with letters to commutation with brackets of words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable [DecidableEq (Rot E)] {D T : Finset (Rot E)}

theorem sym_word_inv (sym : D⁻¹ = D) (x : X ∈ D^n) : X⁻¹ ∈ D^n := by
  have h : X⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨X,x,rfl⟩
  rwa [← inv_pow,sym] at h

theorem sym_word_mul (x : X ∈ D^n) (y : Y ∈ D^m) : X*Y ∈ D^(n+m) := by
  rw [pow_add]
  exact mul_mem_mul x y

theorem sym_word_conj (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X*Y*X⁻¹ ∈ D^l :=
  pow_subset_pow_right one le (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x))

theorem sym_word_pre (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X⁻¹*Y*X ∈ D^l := by
  simpa only [inv_inv] using sym_word_conj sym one (sym_word_inv sym x) y le

theorem ce.central (sym : D⁻¹ = D) (one : 1 ∈ D)
    (w : W ∈ D^r) (x : X ∈ D^m) (y : Y ∈ D^m)
    (fit : 5*m+2*r ≤ l)
    (small : ∀ U ∈ D, ∀ V ∈ D^l, ce ⁅W,U⁆ V ≤ η) :
    ce W ⁅X,Y⁆ ≤ 2*((m:ℝ)*η) := by
  rw [two_mul]
  refine (ce.nested W X Y).trans (add_le_add ?_ ?_)
  · rw [ce.swap]
    apply ce.bracket_word one x
    intro P p U u
    rw [ce.swap]
    exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one x
      (sym_word_conj sym one w y le_rfl) le_rfl) (by omega))
  rw [ce.swap]
  apply ce.bracket_word one y
  intro P p U u
  rw [ce.swap]
  exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one y x le_rfl) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Commutators in a short alphabet commute to high accuracy if the next set of commutators is nearly central. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable [DecidableEq (Rot E)] {D T : Finset (Rot E)}

theorem word_charge (sub : T ⊆ D^r) (x : X ∈ T^n) : X ∈ D^(r*n) := by
  rw [pow_mul]
  exact pow_subset_pow_left sub x

theorem bracket_charge (sym : D⁻¹ = D) (x : X ∈ D^r) (y : Y ∈ D^r) : ⁅X,Y⁆ ∈ D^(4*r) := by
  rw [commutatorElement_def,show 4*r=r+r+r+r by omega]
  exact sym_word_mul (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x)) (sym_word_inv sym y)

theorem ce.meta (sym : D⁻¹ = D) (one : 1 ∈ D) (e : 1 ∈ T) (sub : T ⊆ D^r)
    (x : X ∈ T^n) (y : Y ∈ T^n) (u : U ∈ T^n) (v : V ∈ T^n)
    (fit : 25*(r*n)+8*r ≤ l)
    (small : ∀ A ∈ T, ∀ B ∈ T, ∀ W ∈ D, ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ce ⁅X,Y⁆ ⁅U,V⁆ ≤ (n:ℝ)*((n:ℝ)*(2*((↑(5*(r*n):ℕ):ℝ)*η))) := by
  apply ce.bracket_pair e x y
  intro P p A a B b
  rw [show P⁻¹*⁅U,V⁆*P = ⁅P⁻¹*U*P,P⁻¹*V*P⁆ by simp only [commutatorElement_def];group]
  have hp := word_charge sub p
  have room : r*(n+n)+r*n+r*(n+n) ≤ 5*(r*n) := by ring_nf; exact le_rfl
  apply ce.central sym one (bracket_charge sym (sub a) (sub b))
    (sym_word_pre sym one hp (word_charge sub u) room)
    (sym_word_pre sym one hp (word_charge sub v) room)
    (l := l) (by omega)
  exact small _ a _ b

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single cell of commutator records controls commutation of every difference with the whole test alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Detects (P D : Finset (Rot E)) (ε δ : ℝ) : Prop :=
  ∀ U : Rot E, (∀ W ∈ P, ce W U ≤ ε) → ∀ W ∈ D, ce W U ≤ δ

def ProbeCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (Rot E)] (m j : ℕ) (ε δ : ℝ) : Prop :=
  ∀ D : Finset (Rot E), 1 ∈ D → ∃ P ⊆ D^m, P.card ≤ j ∧ Detects P D ε δ

def AbelCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}, s.Nonempty →
    NearComm s R η → ∃ b, Shrink s b N ∧ Tight b R ρ

theorem ud.probe (U V W : Rot E) : ud ⁅U,W⁆ ⁅V,W⁆ = ce W (U⁻¹*V) := by
  rw [← ud.left U⁻¹,← ud.right (W*V),ce]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ud.orbit (U V W : Rot E) :
    ud (U*W*U⁻¹) (V*W*V⁻¹) = ce W (U⁻¹*V) := by
  rw [← ud.probe,commutatorElement_def,commutatorElement_def,ud.right]

theorem Tight.shift {i : I} (h : Tight b (fun j => (R i)⁻¹*R j) ρ) : Tight b R ρ := by
  intro x hx y hy
  exact (ud.left _ _ _).symm.trans_le (h x hx y hy)

variable {P D : Finset (Rot E)}

theorem Detects.differences (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => ⁅R i,W⁆) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.probe _ _ _).symm.trans_le (rec W w i hi j hj))

theorem Detects.translates (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => R i*W*(R i)⁻¹) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.orbit _ _ _).symm.trans_le (rec W w i hi j hj))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
