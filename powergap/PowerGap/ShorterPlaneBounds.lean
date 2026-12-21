/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.ShorterArcLabels
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterJointCluster
public import PowerGap.ShorterLocalQuadratic
public import PowerGap.SkewCut

/-! Power differences factor into translated copies of a single aligned difference. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


omit [Nontrivial E] in
theorem phase_word (p : NearOn (U⁻¹*V) 1 r η)
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    (U^k)⁻¹ * V^k ∈ (C.filter (fun W => NearOn W 1 r η))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (filter _ C)]
    have a : (U^k)⁻¹*(U⁻¹*V)*U^k ∈ C.filter (fun W => NearOn W 1 r η) :=
      mem_filter.mpr ⟨s k (by omega),p.pull (U^k)⟩
    have b := mul_mem_mul a (ih (fun j hj => s _ (by omega)))
    rw [show ((U^k)⁻¹*(U⁻¹*V)*U^k)*((U^k)⁻¹*V^k) = (U^(k+1))⁻¹*V^(k+1) by
      rw [pow_succ' U,pow_succ' V];group] at b
    exact b

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem CoreBudget.long (z : CoreBudget E ε η δ H m r) (p : δ ≤ 1) :
    finrank ℝ E ≤ m := by
  have a : (finrank ℝ E:ℝ) ≤ m := by
    have v := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (pow_le_one₀ z.tol p (n := 2))
    linarith only [z.many,v,Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  exact_mod_cast a

theorem ArcControl.powers (g : ArcControl E C J K r η δ ρ)
    (small : δ ≤ 1) (km : k ≤ finrank ℝ E)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    separation (U^k) (V^k) ≤ ρ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  have lim := km.trans (z.long small)
  have e := ((p.subset (show B ⊆ C from filter_subset _ _)).words g.scalar b z.powers
    z.nn z.tiny z.few z.scale z.room z.dim w lim (phase_word a s)).2
  have nn := z.scale
  apply e.frame_close (by positivity) g.scale
  have le : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
    refine le_trans ?_ z.walk
    gcongr
  have h := g.fit
  unfold dR at *
  rw [Nat.cast_add] at h
  linarith only [le,h,Nat.cast_nonneg (α := ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (sq_nonneg (3*η))]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Uniform power distances control the adjoint average without multiplying by the number of terms. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {L : ℕ}

omit [FiniteDimensional ℝ E] in
theorem turn_power (U V : Rot E) (k : ℕ) : (turn V U)^k = turn (V^k) U := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,turn,turn,turn]
    group

omit [FiniteDimensional ℝ E] in
theorem motion_flat (l : 0 < L) (h : ∀ k < L, ‖(U^k) x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ δ := by
  have lp : (0:ℝ) < L := by positivity
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (s := range L) (fun i hi => h i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

theorem motion_conjugate (p : 0 < L)
    (h : ∀ k < L, separation ((turn W U)^k) ((turn W V)^k) ≤ δ) :
    ‖adAverage W L (point (U⁻¹*V))-point (U⁻¹*V)‖ ≤ δ := by
  unfold adAverage adSum
  simp only [map_pow adRot]
  refine motion_flat p (fun k hk => ?_)
  rw [← map_pow adRot,turn_relative,← turn_power,← turn_power]
  exact h k hk

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! One representative per cluster of scalar multiples at the coarse scale. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {a₀ b₀ c₀ : Finset (Rot E)}

structure Mesh (J : E →L[ℝ] E) (A B : Finset (Rot E)) : Prop where
  subset : B ⊆ A
  low : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → bias J (U⁻¹*V) < 1/50
  covers : ∀ U ∈ A, ∃ V ∈ B, 1/50 ≤ bias J (V⁻¹*U)

variable [Nontrivial E]

theorem mesh_exists (s : ScalarList J K) (a₀ : Finset (Rot E)) :
    ∃ b₀, Mesh J a₀ b₀ := by
  have sym (U V : Rot E) : bias J (U⁻¹*V) = bias J (V⁻¹*U) := by
    rw [← bias_reverse s,mul_inv_rev,inv_inv]
  have refl (U : Rot E) (_ : U ∈ a₀) : 1/50 ≤ bias J (U⁻¹*U) := by
    simp only [inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  obtain ⟨a,u,w,f⟩ := score_net a₀ (fun U V => bias J (U⁻¹*V)) _ sym refl
  exact ⟨a,u,w,f⟩

omit [Nontrivial E] in
theorem Mesh.nonempty (p : Mesh J a₀ b₀) (h : a₀.Nonempty) : b₀.Nonempty := by
  obtain ⟨x,w⟩ := h
  obtain ⟨y,v,_⟩ := p.covers x w
  exact ⟨y,v⟩

theorem Mesh.apart (p : Mesh J a₀ b₀) : Apart b₀ 1 := by
  intro U u V v n
  by_contra! d
  have k := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at k
  linarith only [k,real_le_bias J (U⁻¹*V),p.low U u V v n]

omit [Nontrivial E] in
theorem Mesh.assign (p : Mesh J a₀ b₀) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a₀, f U ∈ b₀ ∧ 1/100 < bias J ((f U)⁻¹*U) := by
  have w (U : Rot E) : ∃ V, U ∈ a₀ → V ∈ b₀ ∧ 1/100 < bias J (V⁻¹*U) := by
    by_cases u : U ∈ a₀
    · obtain ⟨V,v,g⟩ := p.covers U u
      exact ⟨V,fun _ => ⟨v,(by norm_num : (1:ℝ)/100 < 1/50).trans_le g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Choosing one point of a finite set per occurring pair of labels. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {L : Type} [DecidableEq L]

theorem label_reps {I : Type} [DecidableEq I] [Nonempty I]
    {s : Finset I} (f : I → L) :
    ∃ c ⊆ s, c.card ≤ (s.image f).card ∧ ∀ x ∈ s, ∃ y ∈ c, f y = f x := by
  have u (z : L) : ∃ y : I, z ∈ s.image f → y ∈ s ∧ f y = z := by
    by_cases p : z ∈ s.image f
    · obtain ⟨y,v,h⟩ := mem_image.mp p
      exact ⟨y,fun _ => ⟨v,h⟩⟩
    exact ⟨Classical.arbitrary I,fun w => (p w).elim⟩
  choose g a using u
  refine ⟨(s.image f).image g,?_,card_image_le,fun x hx => ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (a z hz).1
  have e := mem_image_of_mem f hx
  exact ⟨g (f x),mem_image_of_mem g e,(a (f x) e).2⟩

theorem paired_reps {T : Type} [DecidableEq T]
    {s : Finset T} {a₀ : Finset L} (f : T → L) (g : s → ℕ)
    (u : ∀ i ∈ s, f i ∈ a₀) (v : (univ.image g).card ≤ n) :
    ∃ c ⊆ s, c.card ≤ n*a₀.card ∧
      ∀ x : s, ∃ y : s, y.val ∈ c ∧ f y.val = f x.val ∧ g y = g x := by
  by_cases h : Nonempty s
  · let k := fun x : s => (g x,f x.val)
    obtain ⟨b,_,z,j⟩ := label_reps (s := univ) k
    have t : univ.image k ⊆ (univ.image g) ×ˢ a₀ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem g hx,u x.val x.property⟩
    have r := (card_le_card t).trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ v))
    refine ⟨b.image Subtype.val,?_,card_image_le.trans (z.trans r),fun x => ?_⟩
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property
    obtain ⟨y,hy,p⟩ := j x (mem_univ _)
    exact ⟨y,mem_image_of_mem _ hy,congrArg Prod.snd p,congrArg Prod.fst p⟩
  exact ⟨∅,empty_subset _,by simp,fun x => (h ⟨x⟩).elim⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Record just one scalar phase per long word, and thin the short family without any phase cost. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! An orbit bound at a fixed coarse separation. A phase is recorded once for each conjugate. The same label works for all powers. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Comparison of short words on the plane with their preimages in the original space. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! On the high spectral subspace of AA* a left approximate identity acts almost trivially. -/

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

theorem co_plane (small : ‖vec (A-1)‖^2 ≤ 10*r)
    (low : ‖adjoint A * Pᗮ.starProjection‖ ≤ 1/2) :
    finrank ℝ Pᗮ ≤ 160*r := by
  have z : ‖vec (adjoint A-1)‖^2 ≤ 10*r := by
    rwa [← (show adjoint (1:E →L[ℝ] E) = 1 from adj_id),
      ← map_sub,vec_adjoint]
  obtain ⟨Q,h,q⟩ := core_cut z
  by_contra! more
  have a := P.finrank_add_finrank_orthogonal
  obtain ⟨x,u,w⟩ := perp_unit ((add_rank_bound P Q).trans_lt (by omega))
  have f := orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) u
  have k := orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) u
  have y := ((adjoint A * Pᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  have v := (((adjoint A-1) * Qᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr f,w,mul_one] at y
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr k,sub_apply,one_apply_eq_self,
    w,mul_one,norm_sub_rev] at v
  have c := norm_sub_le_norm_sub_add_norm_sub x (adjoint A x) 0
  rw [sub_zero,sub_zero] at c
  linarith only [y,v,w,c]

theorem active_projection (cut : HighCut (adjoint F*F) P B g)
    (small : ‖F‖ ≤ 1) (fix : ‖A * adjoint F‖ ≤ δ) :
    ‖A * P.starProjection‖ ≤ δ*g⁻¹*g⁻¹ := by
  have e := cut.commutes (X := adjoint F*F) rfl
  rw [← cut.normalize,e,← mul_assoc,← mul_assoc,← mul_assoc]
  have h := (norm_mul_le (A*adjoint F) F).trans
    ((mul_le_of_le_one_right (norm_nonneg _) small).trans fix)
  have k := (norm_mul_le (A*adjoint F*F) B).trans
    (mul_le_mul h cut.bound (norm_nonneg _) ((norm_nonneg _).trans h))
  exact (norm_mul_le _ _).trans (mul_le_mul k cut.bound (norm_nonneg _)
    ((norm_nonneg _).trans k))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Averaging under conjugation preserves a family of left almost-identities on a contraction. -/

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
theorem blend_bound (p : ‖A‖ ≤ a) (q : ‖B‖ ≤ a) : ‖blend A B‖ ≤ a := by
  rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A B,p,q]

variable [Nontrivial E]

theorem conjugate_blend (U : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (ex : δ < commError A U) :
    let X := blend (op U*A*op U⁻¹) A
    ‖X‖ ≤ ‖A‖ ∧ ‖vec (X-1)‖^2 ≤ ‖vec (A-1)‖^2 ∧
      ‖vec X‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have iso (M : E →L[ℝ] E) : ‖vec (op U*M*op U⁻¹)‖^2 = ‖vec M‖^2 := by
    rw [vec_scale,vec_scale,frame_right,frame_left]
  refine ⟨blend_bound (by rw [op_right,op_left]) le_rfl,?_,?_⟩
  · have z := iso (A-1)
    rw [mul_sub,mul_one,sub_mul,← map_mul,mul_inv_cancel,map_one] at z
    have y := blend_step (op U*A*op U⁻¹) A 1 (a := ‖vec (A-1)‖^2)
      (by rw [one_mul]; exact z.le) (by rw [one_mul])
    rwa [one_mul] at y
  rw [commError_as_conjugate,norm_sub_rev] at ex
  have h := pow_le_pow_left₀ pos (ex.le.trans (norm_lt_vec _)) 2
  linarith only [iso A,blend_energy (op U*A*op U⁻¹) A,h]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem blend_restrict (p : ‖B * op U * A‖ ≤ ε) (q : ‖B*A‖ ≤ ε) :
    ‖B * blend (op U*A*op U⁻¹) A‖ ≤ ε := by
  rw [blend,mul_smul_comm,mul_add,← mul_assoc B (op U*A),← mul_assoc B (op U)]
  exact blend_bound (by rw [op_right]; exact p) q

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Conjugation descent with a reserve of short translates for each approximate identity. -/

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

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def Active (C D : Finset (Rot E)) (m : ℕ) (ε : ℝ) (A : E →L[ℝ] E) :=
  ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ C, ‖(op W-1)*op U*A‖ ≤ ε

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Active.blend (active : Active C D (j+1) ε A) (v : V ∈ D) :
    Active C D j ε (blend (op V*A*op V⁻¹) A) := by
  intro i hi U u W w
  apply blend_restrict _ (active i (by omega) U u W w)
  rw [mul_assoc (op W-1),← map_mul]
  exact active (i+1) (by omega) (U*V) (by rw [pow_succ]; exact mul_mem_mul u v) W w

theorem Active.smooth (active : Active C D m ε A)
    (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 1) (close : ‖vec (A-1)‖^2 ≤ a) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧
      (∀ W ∈ C, ‖(op W-1)*B‖ ≤ ε) ∧ ∀ U ∈ D, commError B U ≤ δ := by
  by_contra! bad
  have move (k : ℕ) (le : k ≤ m) : ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧ Active C D (m-k) ε B ∧
      ‖vec B‖^2 + k*δ^2/4 ≤ finrank ℝ E := by
    induction k with
    | zero =>
      refine ⟨A,bound,close,active,?_⟩
      simpa using (vec_bound A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) bound))
    | succ k ih =>
      obtain ⟨B,b,g,z,f⟩ := ih (by omega)
      have eq (W : Rot E) (w : W ∈ C) : ‖(op W-1)*B‖ ≤ ε := by
        have y := z 0 (Nat.zero_le _) 1 (by simp) W w
        rwa [map_one,mul_one] at y
      obtain ⟨U,u,d⟩ := bad B b g eq
      obtain ⟨j,t,h⟩ := conjugate_blend U B pos d
      rw [show m-k = m-(k+1)+1 by omega] at z
      refine ⟨_,j.trans b,t.trans g,z.blend u,?_⟩
      rw [Nat.cast_succ]
      linarith only [h,f]
  obtain ⟨B,_,_,_,p⟩ := move m le_rfl
  linarith only [p,many,sq_nonneg ‖vec B‖]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common contraction almost commuting with all generators and fixed on the left by all the near identities. -/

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

theorem ArcControl.active (g : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      (∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  obtain ⟨T,H,k,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  let F := S.filter (fun V => NearOn V 1 (r+r) (3*η))
  have t : Active F D m δ A := by
    intro i hi U u W v
    obtain ⟨q,e⟩ := mem_filter.mp v
    have x := h (U⁻¹*W*U) (mem_filter.mpr ⟨conjugates i hi U u W q,e.pull U⟩)
    rw [← op_left U] at x
    rw [← mul_assoc,mul_sub,mul_one,← map_mul,← mul_assoc,
      mul_inv_cancel_left,map_mul] at x
    rwa [sub_mul,one_mul]
  obtain ⟨B,x,y,w,q⟩ := t.smooth z.tol many f a
  exact ⟨B,x,y,fun V v hn => w V (mem_filter.mpr ⟨v,hn⟩),q⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single large plane is nearly invariant and controls all the near identities. -/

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

structure CommonPlane (D S : Finset (Rot E)) (P : Submodule ℝ E) (r : ℕ) (η ε : ℝ) : Prop where
  codim : finrank ℝ Pᗮ ≤ 160*r
  active : ∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*P.starProjection‖ ≤ ε
  invariant : ∀ U ∈ D, commError P.starProjection U ≤ ε

theorem ArcControl.plane (arc : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, CommonPlane D S P r η ε := by
  obtain ⟨A,b,f,w,t⟩ := arc.active conjugates many
  obtain ⟨P,B,h⟩ := gram_cut (adjoint A) pos small
  have v : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map A).le.trans b
  have z := h.tiny.trans (Real.sqrt_le_iff.mpr
    ⟨by norm_num,low.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)⟩)
  refine ⟨P,co_plane f z,?_,?_⟩
  · intro W u y
    apply le_trans _ scale
    apply active_projection h v
    rw [adjoint_adjoint]
    exact w W u y
  intro U u
  have p := commError_gram v ((commError_adjoint A U).le.trans (t U u))
  exact (h.proj (op U)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ g⁻¹))
    (sq_nonneg _)).trans cut)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A scalar approximation on a large subspace survives conjugation. Its phase cancels in a commutator. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Passing from the trace dichotomy on original words to a commutator bound on compressed words. -/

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
end BGT.Gap.Power.Rotations.Shorter
end
