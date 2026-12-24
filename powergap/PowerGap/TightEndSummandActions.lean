/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Cap
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.SummandPolar
public import PowerGap.Threshold
public import PowerGap.TightEndArcRep
public import PowerGap.TightEndBulkCycle
public import PowerGap.TightEndPlaneCommon
public import PowerGap.TightEndPowerSieve

/-! Record just one scalar phase per long word, and thin the short family without any phase cost. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem Mesh.refine (p : Mesh J a₀ b₀) (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, U⁻¹*V ∈ C) :
    ∃ c₀ ⊆ a₀, c₀.card ≤ 2^((l+3)*2)*b₀.card ∧
      ∀ X ∈ a₀, ∃ Y ∈ c₀, NearOn (Y⁻¹*X) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  obtain ⟨f,w⟩ := p.assign
  let B := fun X : a₀ => (f X.val)⁻¹*X.val
  have h (X : a₀) (_ : X ∈ univ) : B X ∈ C :=
    c _ (p.subset (w X X.property).1) _ X.property
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (w X X.property).2)
  obtain ⟨a,v,b,t⟩ := paired_reps f u (fun X hx => (w X hx).1) cost
  refine ⟨a,v,b,fun X hx => ?_⟩
  obtain ⟨Y,y,b',e⟩ := t ⟨X,hx⟩
  have l := k Y (mem_univ _) ⟨X,hx⟩ (mem_univ _) e
  unfold B at l
  simp only [b',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at l
  exact ⟨Y,y,l⟩

omit [Nontrivial E] in
theorem Mesh.thin (p : Mesh J a₀ b₀) (g : ArcControl E C J K r η δ ρ)
    (c : ∀ U ∈ b₀, ∀ V ∈ b₀, U⁻¹*V ∈ C) :
    ThinFamily b₀ id J := by
  obtain ⟨_,_,_,_,_,u,b,z⟩ := g.access
  intro X hx Y hy v
  exact b.small ((u.one z.steps (c X hx Y hy)).mem (by decide) z.powers) z.nn z.tiny
    (p.low X hx Y hy v)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An orbit bound at a fixed coarse separation. A phase is recorded once for each conjugate. The same label works for all powers. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


variable {N L : ℕ}

theorem ArcControl.orbit (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (sm : δ ≤ 1) (p : 0 < L) (d : L ≤ finrank ℝ E)
    (m : Mesh J (a₀.image (turn W)) b₀)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, ∀ j < L,
      ((turn W U)^j)⁻¹ * ((turn W U)⁻¹ * turn W V) * (turn W U)^j ∈ C)
    (bound : ∀ U ∈ a₀, ∀ B : Finset a₀,
      (∀ V ∈ B, ‖adAverage W L (point (U⁻¹*V.val)) - point (U⁻¹*V.val)‖ ≤ ρ) →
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
    simpa using c U b X.val X.property 0 p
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
  refine bound X X.property B (fun Y hY => motion_conjugate p (fun n hn => ?_))
  have e := (mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm
  have f' : F X = F Y := congrArg Prod.snd e
  have a := k X (mem_univ _) Y (mem_univ _) (congrArg Prod.fst e)
  unfold R at a
  rw [f',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at a
  exact g.powers sm (hn.le.trans d) a (fun i hi => c X X.property Y Y.property i (hi.trans hn))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Comparison of short words on the plane with their preimages in the original space. -/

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

variable {L L' L'' : Rot P}

theorem shadows_unit (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ‖(op U-1)*P.starProjection‖ ≤ ε)
    (nn : 0 ≤ δ) (e : 0 ≤ ε) : ud L 1 ≤ δ+ε := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,map_one,one_apply_eq_self,op_apply,← P.subtypeₗᵢ.norm_map,
    map_sub,add_mul]
  have h := (((op U-1)*P.starProjection).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_mem_subspace_eq_self] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (v:E)) _).trans
    (add_le_add ?_ h)
  rw [norm_sub_rev]
  exact w v

theorem shadows_on (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ud L 1 ≤ ε) (rank : finrank ℝ Pᗮ ≤ r) :
    NearOn U 1 r (δ+ε) := by
  refine ⟨Pᗮ,rank,?_⟩
  intro x h
  rw [orthogonal_orthogonal] at h
  let v : P := ⟨x,h⟩
  have f := ((op L-op (1:Rot P)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [sub_apply,map_one,one_apply_eq_self,op_apply,← P.subtypeₗᵢ.norm_map,map_sub] at f
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.subtypeₗᵢ (L v)) _).trans
    (add_le_add (w v) f)

variable [Nontrivial E]

theorem shadows_high (J : E →L[ℝ] E) (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ud L 1 ≤ ε) (rank : finrank ℝ Pᗮ ≤ r)
    (nn : 0 ≤ δ+ε) (dim : 8*(r:ℝ)+2*dR E*(δ+ε)^2 ≤ dR E) :
    1/100 < bias J U := by
  have a : NearOn (1⁻¹*U) 1 r (δ+ε) := by simpa using shadows_on w bound rank
  simpa using close_high J (a.frame_close nn (by norm_num : (0:ℝ) ≤ 1)
    (by simpa using dim))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A scalar approximation on a large subspace survives conjugation. Its phase cancels in a commutator. -/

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

theorem NearOn.pull_phase (a : NearOn V (scaleMatrix J u) r η) (U : Rot E)
    (c : J*op U = op U*J) :
    NearOn (U⁻¹*V*U) (scaleMatrix J u) r η := by
  obtain ⟨P,g,p⟩ := a
  refine ⟨P.map (op U⁻¹).toLinearMap,(finrank_map_le _ _).trans g,?_⟩
  intro x hx
  have h : U x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have w := (mem_orthogonal _ _).mp hx (op U⁻¹ y)
      (show op U⁻¹ y ∈ P.map (op U⁻¹).toLinearMap from ⟨y,hy,rfl⟩)
    rw [← adj_op_inv,adjoint_inner_left] at w
    exact w
  have f := p (U x) h
  rw [U.norm_map] at f
  have s : scaleMatrix J u * op U = op U * scaleMatrix J u := by
    rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,c,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one]
  have b := DFunLike.congr_fun s x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,op_apply,op_apply] at b
  change ‖U.symm (V (U x)) - scaleMatrix J u x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply,← b]

theorem NearOn.switch (a : NearOn U (scaleMatrix J u) r η)
    (s : ScalarList J K) (e : 0 ≤ η) (c : J*op V = op V*J) :
    NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η) := by
  have b := a.translate (a.pull_phase V c) s (by simpa using e)
  rw [mul_inv_rev]
  rwa [mul_assoc,← mul_assoc V⁻¹]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Passing from the trace dichotomy on original words to a commutator bound on compressed words. -/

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

/-- A plane accompanied by its two word envelopes. The outer envelope contains
all relatives that will need a phase estimate. -/
structure PlaneBounds (J K : E →L[ℝ] E) (D S C : Finset (Rot E))
    (P : Submodule ℝ E) (r : ℕ) (η ε δ ρ σ d τ : ℝ) : Prop where
  arc : ArcControl E C J K r η δ ρ
  plane : CommonPlane D S P r η ε
  left : ∀ V ∈ D, J*op V = op V*J
  letter : D ⊆ C
  diff : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ C
  pair : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ S
  bracket : ∀ U ∈ D, ∀ V ∈ D, (V*U)⁻¹*(U*V) ∈ S
  pos : 0 ≤ ε
  radius : 0 ≤ d
  price : 0 ≤ σ
  large : 8*((160*r:ℕ):ℝ)+2*dR E*(σ+σ+(d+d))^2 ≤ dR E
  slack : (σ+σ)+(σ+σ)+ε ≤ τ

theorem PlaneBounds.above (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (w : Shadows P.subtypeₗᵢ U L σ) (near : ud L 1 ≤ d) :
    1/100 < bias J U := by
  have h := p.price
  have g := p.radius
  exact shadows_high J (shadows_relax w (le_add_of_nonneg_right h))
    (near.trans (le_add_of_nonneg_right g)) p.plane.codim (by positivity) p.large

theorem PlaneBounds.move (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (a : U ∈ D) (b : V ∈ D)
    (w : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (near : ud L 1 ≤ d) : ce L N ≤ τ := by
  obtain ⟨u,_,f⟩ := p.arc.phase (p.letter a) (p.above w near)
  have k := p.plane.active _ (p.bracket U a V b) (f.switch p.arc.scalar p.arc.nonneg (p.left V b))
  have z := p.price
  have s : Shadows P.subtypeₗᵢ ((V*U)⁻¹*(U*V)) ((N*L)⁻¹*(L*N)) ((σ+σ)+(σ+σ)) :=
    (v.mul w).symm.mul (w.mul v)
  have c := shadows_unit s k (by positivity) p.pos
  rw [ud.unit_rel,ud.symm] at c
  exact c.trans p.slack

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Spectral gaps are stable under unions and differences. Close to each index there is a separated set. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

theorem separated_union (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s ∪ t) z g := by
  intro i hi j hj
  rcases mem_union.mp hi with u|v
  · exact a i u j (fun h => hj (mem_union.mpr (Or.inl h)))
  exact b i v j (fun h => hj (mem_union.mpr (Or.inr h)))

theorem separated_sdiff (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s \ t) z g := by
  intro i hi j hj
  obtain ⟨u,v⟩ := mem_sdiff.mp hi
  by_cases r : j ∈ s
  · rw [abs_sub_comm]
    exact b j (Classical.byContradiction fun x => hj (mem_sdiff.mpr ⟨r,x⟩)) i v
  exact a i u j r

variable [Fintype I]

theorem ball_inside (a : Rotations.Separated s z g) {i : I} (hi : i ∈ s)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) :
    ∃ t ⊆ s, i ∈ t ∧ t ⊆ around z w i ∧ Rotations.Separated t z g := by
  obtain ⟨h,p,q,x⟩ := empty_bin (fun j => |z i-z j|) pos
  let t := s.filter (fun j => |z i-z j| ≤ h)
  refine ⟨t,filter_subset _ _,mem_filter.mpr ⟨hi,by simpa using p⟩,?_,?_⟩
  · intro j u
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.trans (q.trans size)⟩
  intro j u k v
  obtain ⟨b,c⟩ := mem_filter.mp u
  by_cases d : k ∈ s
  · have l := (x k).resolve_left (fun y => v (mem_filter.mpr ⟨d,y⟩))
    have o := abs_add_le (z i-z j) (z j-z k)
    rw [sub_add_sub_cancel] at o
    linarith only [c,l,o]
  exact a j b k d

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Fill a separated summand to the target size with less than twice the target rank. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

variable [Fintype I]

theorem Scattered.pack (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w)
    (far : Rotations.Separated s z g) (many : d + 4*m ≤ 4*s.card) :
    ∃ t ⊆ s, m ≤ t.card ∧ t.card ≤ 2*m ∧ Rotations.Separated t z g := by
  let B := s.powerset.filter (fun t => t.card ≤ m ∧ Rotations.Separated t z g)
  have ne : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨t,ht,last⟩ := exists_max_image _ Finset.card ne
  obtain ⟨h,u,v⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp h
  have count : d ≤ 4*(s \ t).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨i,a,b⟩ := light _ count
  obtain ⟨r,y,p,j,k⟩ := ball_inside (separated_sdiff far v) a pos size
  have incl := union_subset sub (y.trans sdiff_subset)
  have cut := separated_union v k
  refine ⟨t ∪ r,incl,?_,(card_union_le _ _).trans ?_,cut⟩
  · by_contra! less
    have strict : t ⊂ t ∪ r :=
      ⟨subset_union_left,fun e => (mem_sdiff.mp a).2 (e (mem_union.mpr (Or.inr p)))⟩
    exact (card_lt_card strict).not_ge
      (last _ (mem_filter.mpr ⟨mem_powerset.mpr incl,less.le,cut⟩))
  have l := (card_le_card j).trans b
  omega

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Select a specified number of disjoint summands with a quantitative gap on each boundary. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

structure Selection (z : I → ℝ) (g : ℝ) (m : ℕ) (c : Finset (Finset I)) : Prop where
  disjoint : (c : Set (Finset I)).PairwiseDisjoint id
  dims : ∀ t ∈ c, m ≤ t.card ∧ t.card ≤ 2*m
  gaps : ∀ t ∈ c, Rotations.Separated t z g

variable [Fintype I]

theorem Scattered.chunks (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    (far : Rotations.Separated s z g) (many : d + 8*q*m ≤ 4*s.card) :
    ∃ c : Finset (Finset I), c.card = q ∧ Selection z g m c ∧ ∀ t ∈ c, t ⊆ s := by
  induction q generalizing s with
  | zero =>
    refine ⟨∅,rfl,⟨?_,by simp,by simp⟩,by simp⟩
    intro i hi
    simp at hi
  | succ q ih =>
    rw [Nat.mul_succ,add_mul] at many
    obtain ⟨t,u,x,y,h⟩ := light.pack pos size far (by omega)
    obtain ⟨c,a,b,f⟩ := ih (separated_sdiff far h) (by rw [card_sdiff_of_subset u]; omega)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    refine ⟨insert t c,by rw [card_insert_of_notMem ne,a],⟨?_,?_,?_⟩,?_⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact (e rfl).elim
      · exact z _ hj₀
      · exact (z _ hi₀).symm
      exact b.disjoint hi₀ hj₀ e
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,y⟩
      exact b.dims _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact b.gaps _ hi
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact u
    exact (f i hi).trans sdiff_subset

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Averaging over a reflection removes one commutator without enlarging the other errors. -/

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

def symmetrize (U : Rot E) (A : E →L[ℝ] E) := blend A (op U*A*op U)

omit [FiniteDimensional ℝ E] in
theorem symm_bound (U : Rot E) (A : E →L[ℝ] E) :
    ‖symmetrize U A‖ ≤ ‖A‖ :=
  blend_bound le_rfl (by rw [op_right,op_left])

omit [FiniteDimensional ℝ E] in
theorem symm_fixed (square : U*U = 1) (A : E →L[ℝ] E) :
    symmetrize U A * op U = op U * symmetrize U A := by
  have s : op U * op U = 1 := by rw [← map_mul,square,map_one]
  rw [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
    mul_assoc (op U*A),s,mul_one,← mul_assoc (op U) (op U*A),
    ← mul_assoc (op U) (op U),s,one_mul,add_comm]

omit [FiniteDimensional ℝ E] in
theorem symm_dist (square : U*U = 1) (err : commError A U ≤ δ) :
    ‖symmetrize U A - A‖ ≤ δ := by
  have h : A - symmetrize U A = ((1:ℝ)/2) • ((A*op U-op U*A)*op U) := by
    rw [symmetrize,blend,sub_mul,mul_assoc A,← map_mul,square,map_one,mul_one]
    module
  rw [norm_sub_rev,h,norm_smul,Real.norm_of_nonneg (by norm_num),op_right]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans err

omit [FiniteDimensional ℝ E] in
theorem symm_error (com : op V*op U = op U*op V) (A : E →L[ℝ] E) :
    commError (symmetrize U A) V ≤ commError A V := by
  have e : symmetrize U A*op V-op V*symmetrize U A =
      symmetrize U (A*op V-op V*A) := by
    simp only [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
      ← smul_sub,mul_sub,sub_mul]
    rw [mul_assoc (op U*A),← com,← mul_assoc (op U*A),mul_assoc (op U) A,
      ← mul_assoc (op V) (op U*A),← mul_assoc (op V) (op U),com,
      mul_assoc (op U) (op V)]
    abel_nf
  rw [commError,e]
  exact symm_bound _ _

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The cost of enforcing a finite list of commuting reflection symmetries adds linearly. -/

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

variable {I : Type} [DecidableEq I] {s : Finset I} {R : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem symmetrize_family (square : ∀ i ∈ s, R i * R i = 1)
    (com : ∀ i ∈ s, ∀ j ∈ s, op (R i)*op (R j) = op (R j)*op (R i))
    (err : ∀ i ∈ s, commError A (R i) ≤ δ) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ ‖A‖ ∧ ‖B-A‖ ≤ s.card*δ ∧
      (∀ i ∈ s, B*op (R i) = op (R i)*B) ∧
      ∀ V : Rot E, (∀ i ∈ s, op V*op (R i) = op (R i)*op V) →
        commError B V ≤ commError A V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,by simp,by simp,fun _ _ => le_rfl⟩
  | @insert i s hi ih =>
    have inc : s ⊆ insert i s := subset_insert _ _
    have e := mem_insert_self i s
    obtain ⟨B,b,y,z,q⟩ := ih (fun j v => square _ (inc v))
      (fun j v k w => com _ (inc v) _ (inc w)) (fun j v => err _ (inc v))
    have h := q (R i) (fun j v => com _ e _ (inc v))
    have p := symm_dist (square _ e) (h.trans (err _ e))
    refine ⟨symmetrize (R i) B,(symm_bound _ _).trans b,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ B _).trans (add_le_add p y)
    · intro j v
      rcases mem_insert.mp v with rfl|w
      · exact symm_fixed (square _ e) _
      have a := symm_error (com j (inc w) i e) B
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [commError,z j w,sub_self,norm_zero] using a)
        (norm_nonneg _)
    intro V r
    exact (symm_error (r i e) B).trans (q _ (fun j w => r _ (inc w)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A reflection has twice the commutator norm of the corresponding orthogonal projection. -/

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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Correct simultaneously on a family of almost invariant summands using one polar factor. -/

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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Restrict products to a family of invariant spaces. Values away from the subgroup are irrelevant. -/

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

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

structure Actions (H : Subgroup (Rot E)) (P : ∀ i, Rot E → Rot (F' i)) : Prop where
  unit (i : J) : P i 1 = 1
  mul (i : J) {U V : Rot E} (u : U ∈ H) (v : V ∈ H) : P i (U*V) = P i U * P i V

theorem Actions.inv (act : Actions H P) (i : J) (u : U ∈ H) : P i U⁻¹ = (P i U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← act.mul i (H.inv_mem u) u,inv_mul_cancel,act.unit]

theorem Actions.bracket (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i ⁅U,V⁆ = ⁅P i U,P i V⁆ := by
  rw [commutatorElement_def,commutatorElement_def,
    act.mul i (H.mul_mem (H.mul_mem u v) (H.inv_mem u)) (H.inv_mem v),
    act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u,act.inv i v]

theorem Actions.conj (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i (U*V*U⁻¹) = P i U*P i V*(P i U)⁻¹ := by
  rw [act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The subgroup preserving the chosen subspaces acts by orthogonal transformations on each one. -/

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
end BGT.Gap.Power.Rotations.TightEnd
end
