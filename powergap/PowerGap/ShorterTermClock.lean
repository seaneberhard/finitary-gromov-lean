/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.ShorterAngleSeparation
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterLocalFitCount
public import PowerGap.ShorterLocalLadder
public import PowerGap.ShorterLocalProbes
public import PowerGap.ShorterPhaseAverage
public import PowerGap.ShorterPowerSieve
public import PowerGap.ShorterSummandActions
public import PowerGap.ShorterTermBoth
public import PowerGap.ShorterTermPrice
public import PowerGap.TraceBlock

/-! An orthogonal correction with exact actions on both subspaces. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

def halfGroup (P : Submodule ℝ E) : Subgroup (Rot E) :=
  subspaceGroup (fun _ : Unit => P)

omit [FiniteDimensional ℝ E] in
theorem half_action (P : Submodule ℝ E) :
    Actions (halfGroup P) (fun _ : Unit => actionAt P) :=
  actions_inside _

omit [FiniteDimensional ℝ E] in
theorem half_shadow (z : X ∈ halfGroup P) :
    Shadows P.subtypeₗᵢ X (actionAt P X) 0 :=
  (show actsInside P X from z ()).witness

omit [FiniteDimensional ℝ E] in
theorem lift_half (z : X ∈ halfGroup P) (a : ud U X ≤ σ) :
    Shadows P.subtypeₗᵢ U (actionAt P X) σ := by
  intro v
  have h : actsInside P X := z ()
  change ‖U (v:E) - (actionAt P X v : E)‖ ≤ _
  rw [← h.eq]
  exact ((op U-op X).le_opNorm (v:E)).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem terminal_correct (p : 0 ≤ ε) (tiny : 2*ε ≤ 1/2)
    (a : commError P.starProjection U ≤ ε) :
    ∃ X ∈ halfGroup P, X ∈ halfGroup Pᗮ ∧ ud U X ≤ 4*ε := by
  obtain ⟨X,v,w⟩ := summand_correction (R:=fun _ : Unit => P) (s:=univ)
    (fun _ _ _ _ => rfl) (fun _ _ => a) p (by simpa using tiny)
  have h := w () (mem_univ _)
  refine ⟨X,fun _ => acts_of_projection h,fun _ => acts_of_projection ?_,?_⟩
  · rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      mul_sub,sub_mul,mul_one,one_mul,h]
  simpa [ud] using v

omit [FiniteDimensional ℝ E] in
theorem half_joint (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) : Both P U (actionAt P X) (actionAt Pᗮ X) σ :=
  ⟨lift_half h a,lift_half w a⟩

omit [FiniteDimensional ℝ E] in
theorem half_joint_close (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) (b : ud (actionAt Pᗮ X) 1 ≤ δ) (dp : 0 ≤ δ) :
    Both P U (actionAt P X) 1 (σ+δ) :=
  ⟨shadows_relax (lift_half h a) (le_add_of_nonneg_right dp),shadows_update (lift_half w a) b⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Recording one column controls the restricted relative action of close pairs. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_columns
    (a : Shadows P.subtypeₗᵢ U L σ) (b : Shadows P.subtypeₗᵢ V N σ)
    (c : ∀ x : P, ‖U (x:E)-V (x:E)‖ ≤ δ*‖x‖) (sp : 0 ≤ σ) (dp : 0 ≤ δ) :
    ud L N ≤ 2*σ+δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have h := three_distances (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
    (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map,norm_sub_rev (P.subtypeₗᵢ _),
    norm_sub_rev (P.subtypeₗᵢ _)] at h
  exact h.trans ((add_le_add (add_le_add (a v) (c v)) (b v)).trans_eq (by ring))

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

theorem TerminalScalar.labels (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (l : ℕ) :
    ∃ u : I → ℕ, (s.image u).card ≤ 2^((l+3)*finrank ℝ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, u i = u j → ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨v,h⟩ := p.base
  let g := fun i => f i (v:E)
  have n (i) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show g i = f i (v:E) from rfl,(f i).norm_map,Submodule.norm_coe,h]
  obtain ⟨u,num,col⟩ := realization s g ((2:ℝ)^l)⁻¹
  refine ⟨u,num.trans (unit_family_cost s g n l),fun i x j y w t => ?_⟩
  exact shadow_columns (b _ x) (b _ y) (p.column (a _ x _ y) t h
    (close_in_cell (by positivity) col i x j y w)) sp (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Monochromatic subfamilies for the main action and the complementary action. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem shrink_label (h : s.Nonempty) (f : I → ℕ) (small : (s.image f).card ≤ k) :
    ∃ b, Shrink s b k ∧ ∀ i ∈ b, ∀ j ∈ b, f i = f j := by
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ small)
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  exact fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm

theorem TerminalScalar.shrink (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (ne : s.Nonempty) (l : ℕ) :
    ∃ t, Shrink s t (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ t, ∀ j ∈ t, ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨u,h,t⟩ := p.labels a b ep sp l
  obtain ⟨v,c,w⟩ := shrink_label ne u h
  exact ⟨v,c,fun i x j y => t i (c.1 x) j (c.1 y) (w _ x _ y)⟩

theorem tail_shrink (h : s.Nonempty) (f : I → Rot E) (l : ℕ) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E)^2)) ∧ Tight b f ((2:ℝ)^l)⁻¹ := by
  have u := unit_family_cost s (fun i => op (f i)) (fun _ _ => norm_op _) l
  rw [BGT.Walks.end_dim] at u
  exact shrink_cost h (by positivity) u

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A cheap complementary record upgrades weak separation to polynomial separation. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

theorem TerminalScalar.keep (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ud (f i) (f j))
    (small : 2*σ+δ ≤ ρ) (fine : 6*σ+2*ε+2*((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E+(finrank ℝ Pᗮ)^2))) ∧
      Tight b (fun i => actionAt Pᗮ (g' i)) ((2:ℝ)^l)⁻¹ ∧
      ∀ i ∈ b, ∀ j ∈ b, i ≠ j → δ < ud (g' i) (g' j) := by
  have y (i) (x : i ∈ s) := half_joint (left _ x) (right _ x) (corr _ x)
  obtain ⟨t,k,w⟩ := p.shrink a (g₀:=fun i => actionAt P (g' i))
    (fun i x => (y _ x).main) ep sp ne l
  obtain ⟨b,h,z⟩ := tail_shrink k.2.1 (fun i => actionAt Pᗮ (g' i)) l
  have m := k.trans h
  rw [← pow_add,← Nat.mul_add] at m
  refine ⟨b,m,z,?_⟩
  intro i x j q e
  by_contra! d
  have near : ud (f i) (f j) ≤ ρ := by
    have s₀ := ud.tri (f i) (g' i) (f j)
    have s₁ := ud.tri (g' i) (g' j) (f j)
    rw [ud.symm (g' j)] at s₁
    linarith only [s₀,s₁,corr i (m.1 x),corr j (m.1 q),small,d]
  have i₀ := w _ (h.1 x) _ (h.1 q) near
  exact (sep _ (m.1 x) _ (m.1 q) e).not_ge
    (((y _ (m.1 x)).distance (y _ (m.1 q)) sp i₀ (z _ x _ q)).trans (by linarith only [fine]))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Use a second column record to align the conjugates at high precision. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem terminal_turn (L N : Rot E) (W : Rot E) :
    ce (L⁻¹*N) W = ud (turn W L) (turn W N) := by
  unfold turn ce
  rw [← ud.left L,← ud.right N⁻¹]
  rw [ud.symm]
  congr 1 <;> group

theorem TerminalScalar.turns (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (w : Shadows P.subtypeₗᵢ W L σ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty) (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ ρ)
    (fine : 6*σ+2*ε+((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ b, ∀ j ∈ b, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ η := by
  let v := fun i => turn L (actionAt P (g' i))
  have h (i) (x : i ∈ s) :
      Shadows P.subtypeₗᵢ (turn W (f i)) (v i) (σ+(σ+σ)) := by
    have y := lift_half (left _ x) (corr _ x)
    exact (y.mul w).mul y.symm
  obtain ⟨b,r,t⟩ := p.shrink (f:=fun i => turn W (f i)) (g₀:=v) a h ep (by positivity) ne l
  refine ⟨b,r,fun i x j y => ?_⟩
  rw [terminal_turn]
  exact (t _ x _ y (tight _ (r.1 x) _ (r.1 y))).trans (by linarith only [fine])

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Word estimates for corrected rotations preserving the distinguished plane. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E]

theorem ud_pair_bound (h : ud U X ≤ ε) (k : ud V Y ≤ δ) :
    ud (U*V) (X*Y) ≤ ε+δ := by
  have a := ud.tri (U*V) (X*V) (X*Y)
  rw [ud.right,ud.left X V Y] at a
  exact a.trans (add_le_add h k)

structure MatchWord (D : Finset (Rot E)) (P : Submodule ℝ E) (L : Rot P)
    (X : Rot E) (ε δ : ℝ) : Prop where
  left : X ∈ halfGroup P
  right : X ∈ halfGroup Pᗮ
  lift : ∃ U ∈ D, ud U X ≤ ε
  align : ce (actionAt P X) L ≤ ε
  short : ud (actionAt Pᗮ X) 1 ≤ δ

variable [DecidableEq (Rot E)]

theorem MatchWord.mul
    (a : MatchWord D P L X ε δ) (b : MatchWord S P L Y σ τ) :
    MatchWord (D*S) P L (X*Y) (ε+σ) (δ+τ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  refine ⟨(halfGroup P).mul_mem a.left b.left,(halfGroup Pᗮ).mul_mem a.right b.right,
    ⟨U*V,mul_mem_mul u v,ud_pair_bound x y⟩,?_,?_⟩
  · rw [(half_action P).mul () a.left b.left]
    exact (ce.mul _ _ _).trans (add_le_add a.align b.align)
  rw [(half_action Pᗮ).mul () a.right b.right]
  exact (ud.unit_mul _ _).trans (add_le_add a.short b.short)

theorem match_words (a : ∀ X ∈ S, MatchWord D P L X ε δ)
    (k : ℕ) (X : Rot E) (x : X ∈ S^k) : MatchWord (D^k) P L X (k*ε) (k*δ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    subst X
    refine ⟨Subgroup.one_mem _,Subgroup.one_mem _,⟨1,by simp,by simp [ud]⟩,?_,?_⟩
    · rw [(half_action P).unit ()]
      simp [ce,ud]
    rw [(half_action Pᗮ).unit ()]
    simp [ud]
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih _ y).mul (a _ z)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Products of the chosen pairs preserve the alignment and keep short lifts. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I]
variable [DecidableEq (Rot E)]

theorem relative_match
    (inside : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ) (bound : σ+σ ≤ ε)
    (align : ∀ i ∈ s, ∀ j ∈ s, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ ε)
    (tight : Tight s (fun i => actionAt Pᗮ (g' i)) δ) :
    ∀ X ∈ relatives s g', MatchWord D P L X ε δ := by
  intro X x
  obtain ⟨i,a,j,b,rfl⟩ := unpack x
  have z := (halfGroup P).inv_mem (left i a)
  have y := (halfGroup Pᗮ).inv_mem (right i a)
  refine ⟨(halfGroup P).mul_mem z (left _ b),(halfGroup Pᗮ).mul_mem y (right _ b),
    ⟨_,inside _ a _ b,(ud_pair_bound ((ud.inv _ _).le.trans (corr _ a))
      (corr _ b)).trans bound⟩,?_,?_⟩
  · rw [(half_action P).mul () z (left _ b),(half_action P).inv () (left _ a)]
    exact align _ a _ b
  rw [(half_action Pᗮ).mul () y (right _ b),(half_action Pᗮ).inv () (right _ a),ud.unit_rel]
  exact tight _ a _ b

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Check the costs at the start and the end of the double transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem end_tolls (big : 6000001 ≤ u) (d : ℕ) :
    (↑(2^(u^555036):ℕ):ℝ)*termE u 555150 ≤ termE u 555120 ∧
    6*termE u 555120+2*termE u 556180 ≤ wordEps (u^555018) ∧
    2*termE u 555120+(2*termE u 556180+((2:ℝ)^(u^555090))⁻¹) ≤
      wordEps (101*u^555000) ∧
    (u^555090+3)*d ≤ d*u^555091 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 555036 < 555150)
      (by decide : 555120 < 555150) le_rfl
  have a := termE_mono big (by decide : 555090 ≤ 555120)
  have b := termE_mono big (by decide : 555090 ≤ 556180)
  have c := termE_gain big (by decide : 555018 < 555090) (by decide)
  have f := termE_pos u 555090
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 555018
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 555000 < 555018)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 555120+(2*termE u 556180+termE u 555090) ≤ termE u 555018
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 555090 < 555091)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^555090 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 556180 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 556180 ≤ 1/2 ∧ 4*termE u 556180+4*termE u 556180 ≤ termE u 555720 ∧
    6*(4*termE u 556180)+2*termE u 556180+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 556180)+2*termE u 556180+((2:ℝ)^(u^555840))⁻¹ ≤ termE u 555720 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 556180)
  have w := termE_mono big (by decide : 555840 ≤ 556180)
  have h := termE_gain big (by decide : 555720 < 555840) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 556180
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 555840 ≤ termE u 555720
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The two polynomial separations both fit into the scalar neighbourhood. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem terminal_radius (big : 6000001 ≤ u) :
    4*termE u 555120+4*invPower (u^18000000) 5 ≤ invPower u 72000000 ∧
    4*termE u 555150+invPower (u^18000000) 5 ≤ invPower (u^17000000) 5 ∧
    2*(4*termE u 556180)+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    termE u 555420+invPower (u^17000000) 5 ≤ invPower u 72000000 := by
  rw [terminal_metric,terminal_metric]
  have a := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 555120)
  have b := invPower_gain big (by decide : 85000000 < 90000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have c := invPower_gain big (by decide : 72000000 < 85000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have p := termE_pos u 555120
  have v := termE_mono big (by decide : 555120 ≤ 555150)
  have w := termE_mono big (by decide : 555120 ≤ 556180)
  have z := termE_mono big (by decide : 555120 ≤ 555420)
  change 4*termE u 555120+4*invPower u 90000000 ≤ invPower u 72000000 ∧
    4*termE u 555150+invPower u 90000000 ≤ invPower u 85000000 ∧
    2*(4*termE u 556180)+invPower u 85000000 ≤ invPower u 72000000 ∧
    termE u 555420+invPower u 85000000 ≤ invPower u 72000000
  constructor <;> [skip;constructor <;> [skip;constructor]] <;>
    linarith only [a,b,c,p,v,w,z]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Select a paired alphabet while accounting for each record separately. -/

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
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

def frontPrice (u r d : ℕ) := (u^40+3)*(d+r^2)+(u^555840+3)*d

set_option maxHeartbeats 750000 in
theorem terminal_front
    (p : TerminalScalar D J P (termE u 556180) (invPower u 72000000))
    (big : 6000001 ≤ u) (z : Shadows P.subtypeₗᵢ W L (4*termE u 556180))
    (pair : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ T) (inside : T ⊆ D)
    (turns : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ 4*termE u 556180)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fixedR u < ud (f i) (f j))
    (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ invPower u 72000000) :
    ∃ b, Shrink s b (2^(frontPrice u (finrank ℝ Pᗮ) (finrank ℝ E))) ∧
      (∀ i ∈ b, ∀ j ∈ b, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) ∧
      ∀ X ∈ relatives b g', MatchWord T P L X (termE u 555720) (termE u 40) := by
  obtain ⟨_,_,_,bound,fine,margin,_⟩ := termE_small big
  have e := (termE_pos u 556180).le
  have r := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) e
  obtain ⟨h,v,y,d⟩ := p.keep (f:=f) e r (fun i x j b => inside (pair i x j b))
    left right corr ne sep (terminal_radius big).2.2.1 fine
  obtain ⟨b,x,c⟩ := p.turns (f:=f) (g':=g') e r z (fun i a j l => turns _ (v.1 a) _ (v.1 l))
    (fun _ a => left _ (v.1 a)) (fun _ a => corr _ (v.1 a)) v.2.1
    (fun _ a _ l => tight _ (v.1 a) _ (v.1 l)) margin
  have q := v.trans x
  rw [← pow_add] at q
  refine ⟨b,q,fun _ a _ l => d _ (x.1 a) _ (x.1 l),?_⟩
  exact relative_match (f:=f) (fun _ a _ l => pair _ (q.1 a) _ (q.1 l))
    (fun _ a => left _ (q.1 a)) (fun _ a => right _ (q.1 a))
    (fun _ a => corr _ (q.1 a)) bound c (y.sub x.1)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Near-identity words commute on the restricted action up to the error of the lifts. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

theorem TerminalScalar.main_ce (p : TerminalScalar D J P ε ρ)
    (a : U ∈ D) (b : V ∈ D) (small : ud U 1 ≤ ρ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (c : Shadows P.subtypeₗᵢ U L σ) (d : Shadows P.subtypeₗᵢ V N σ) :
    ce L N ≤ 6*σ+2*ε := by
  obtain ⟨u,y⟩ := p.phase _ a small
  obtain ⟨K,s⟩ := p.scalar
  obtain ⟨v,h⟩ := p.base
  let A := scaleMatrix J u
  have t := ((op U-op (1:Rot E)).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [Submodule.norm_coe,h,mul_one] at t
  have r := slice_on_one (U:=U) s y h t
  have m : ‖A‖ ≤ 3 := by
    have w : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
    exact (norm_le_norm_sub_add A 1).trans ((add_le_add r w).trans (by linarith))
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have a₁ : ‖(L (N z) : E)-A (N z:E)‖ ≤ (σ+ε)*‖z‖ := by
    have l := c (N z)
    have j := y (N z)
    rw [N.norm_map] at l j
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U (N z:E)) _).trans
      (add_le_add ((norm_sub_rev _ _).le.trans l) j)
  have a₂ : ‖A (N z:E)-V (U (z:E))‖ ≤ (3*σ+ε)*‖z‖ := by
    have j : A (V (z:E)) = V (A (z:E)) :=
      congrArg (fun H : E →L[ℝ] E => H (z:E)) (scale_central (p.central _ b) u).eq
    rw [add_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A (V (z:E))) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,← map_sub]
      exact (A.le_opNorm _).trans (mul_le_mul m (d z) (norm_nonneg _) (by norm_num))
    rw [j,← map_sub,V.norm_map,norm_sub_rev]
    exact y z
  have a₃ := d.mul c z
  change ‖L (N z)-N (L z)‖ ≤ _
  rw [← P.subtypeₗᵢ.norm_map (_-_),map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V (U (z:E))) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (A (N z:E)) _).trans
      (add_le_add a₁ a₂)) a₃).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The complementary motion only has to be small for the first transfer. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem ce_near_unit (U V : Rot E) (h : ud U 1 ≤ δ) : ce U V ≤ δ+δ := by
  have i := ud.tri (U*V) V (V*U)
  have j : ud (U*V) V = ud U 1 := by simpa using ud.right V U 1
  have k : ud V (V*U) = ud U 1 := by simpa using (ud.left V 1 U).trans (ud.symm 1 U)
  rw [j,k] at i
  exact i.trans (add_le_add h h)

theorem MatchWord.gap (p : TerminalScalar D J P ε ρ) (sub : T ⊆ D)
    (a : MatchWord T P L X σ δ) (b : MatchWord T P L Y σ δ) (near : ud X 1 ≤ η)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (room : σ+η ≤ ρ) :
    ce X Y ≤ 6*σ+2*ε+(δ+δ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  have r := p.main_ce (sub u) (sub v) ((ud.tri U X 1).trans
    ((add_le_add x near).trans room)) lim e ep sp (lift_half a.left x) (lift_half b.left y)
  have z := ce_near_unit _ (actionAt Pᗮ Y) a.short
  have ja : Both P X (actionAt P X) (actionAt Pᗮ X) 0 :=
    ⟨half_shadow a.left,half_shadow a.right⟩
  have jb : Both P Y (actionAt P Y) (actionAt Pᗮ Y) 0 :=
    ⟨half_shadow b.left,half_shadow b.right⟩
  have w := (ja.mul jb).distance (jb.mul ja) (by norm_num) r z
  simpa only [ce,add_zero,mul_zero,zero_add] using w

variable [DecidableEq (Rot E)]

theorem outer_gap (p : TerminalScalar D J P ε ρ) (sub : T^k ⊆ D)
    (a : ∀ X ∈ S, MatchWord T P L X σ δ)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (room : k*σ+η ≤ ρ)
    (price : 6*(k*σ)+2*ε+(k*δ+k*δ) ≤ τ) :
    CentralGap S k η τ :=
  fun _ x h _ y => ((match_words a k _ x).gap p sub
    (match_words a k _ y) h (by positivity) ep lim e room).trans price

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The first transfer removes the complementary motion to exponential precision. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] [Nontrivial E] {t : ℕ}
set_option exponentiation.threshold 90000000

theorem terminal_cross (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ relatives s g', MatchWord T P L X σ δ)
    (sub : T^(2^(t^8)+2^(t^8)) ⊆ D)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (fine : k+t^7 ≤ 2^(t^2))
    (room : (↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ+invPower n 5 ≤ ρ)
    (price : 6*((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ)+2*ε+
      ((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ+(↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ) ≤ ((2:ℝ)^(t^8))⁻¹)
    (small : δ ≤ 1/4) (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (g' i) (g' j)) :
    ∃ A, UDSeparated A (invPower n 5) ∧
      s.card ≤ A.card^(t^4)*2^(t^16*finrank ℝ E) ∧
      ∀ X ∈ A, MatchWord (T^(2^(t^8))) P L X ((↑(2^(t^8):ℕ):ℝ)*σ) ((2:ℝ)^k)⁻¹ := by
  have gap := outer_gap p sub a sp ep lim e room price
  obtain ⟨A,w,z,c⟩ := (half_action Pᗮ).transfer (b:=univ) (fun _ x => (a _ x).right) big lo hi
    dim le_rfl fine gap (fun _ x _ _ => (a _ x).short.trans small) ne rfl sep
  refine ⟨A,z,c,fun X x => ?_⟩
  obtain ⟨v,r⟩ := mem_filter.mp (w x)
  have q := match_words a _ X v
  exact ⟨q.left,q.right,q.lift,q.align,r () (mem_univ _)⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A logarithmic parameter gives sufficient precision on the first transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


def firstTurn (t : ℕ) : ℕ := 2^(t^8)
def bothTurns (t : ℕ) := firstTurn t + firstTurn t

theorem first_turn_le (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    bothTurns t ≤ 2^(u^2) := by
  have tp : 0 < t := by omega
  have f := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans lo
  have up := (Nat.le_self_pow (by decide) _).trans lo
  have j := Nat.mul_le_mul_right u (by omega : 2 ≤ u)
  rw [bothTurns,firstTurn,← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by rw [sq];omega)

theorem first_clock (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t) :
    t^4 ≤ u^17000000 ∧ u^17000000 ≤ (2^t)^13700000 ∧ u^555180+t^7 ≤ 2^(t^2) := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have ut := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
  have a := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 13700000)).trans lo
  have b := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) _).trans lo
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _)),?_,?_⟩
  · refine (Nat.pow_le_pow_right up (by decide : 17000000 ≤ 2*13700000)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hi _
  have c := Nat.le_self_pow (by decide : (555180:ℕ) ≠ 0) u
  have d := Nat.mul_le_mul_right (u^555180) (show 2 ≤ u by omega)
  refine (show u^555180+t^7 ≤ u*u^555180 by omega).trans ?_
  rw [← pow_succ']
  refine (Nat.pow_le_pow_left ut _).trans ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem first_errors (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    (bothTurns t:ℝ)*termE u 555720+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    6*((bothTurns t:ℝ)*termE u 555720)+2*termE u 556180+
      ((bothTurns t:ℝ)*termE u 40+(bothTurns t:ℝ)*termE u 40) ≤ ((2:ℝ)^(t^8))⁻¹ ∧
    (firstTurn t:ℝ)*termE u 555720 ≤ termE u 555420 := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have f : (bothTurns t:ℝ) ≤ tower u 2 := by
    rw [← Summand.tower_nat]
    exact Nat.cast_le.mpr (first_turn_le big lo)
  have h : (bothTurns t:ℝ)*termE u 555720 ≤ termE u 555420 :=
    tower_fraction b (by decide) (by decide) f
  have a : (bothTurns t:ℝ)*termE u 40 ≤ termE u 4 :=
    tower_fraction b (by decide) (by decide) f
  have r := (terminal_radius b).2.2.2
  refine ⟨(add_le_add h le_rfl).trans r,?_,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right (firstTurn t) _)) (termE_pos _ _).le).trans h⟩
  have j : t^8 ≤ u^2 := ((Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 8 ≤ 13700000)).trans lo).trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ (wordEps_mono j)
  change _ ≤ termE u 2
  linarith only [a,h,termE_mono b (by decide : 4 ≤ 555420),
    termE_mono b (by decide : 4 ≤ 556180),
    termE_gain b (by decide : 2 < 4) (by decide),termE_pos u 4]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
