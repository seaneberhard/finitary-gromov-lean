/- Growth project. Greedy packing in the target.
   Apache-2.0. -/
module
public import PowerGap.BeyondFrames
public import PowerGap.BeyondAverages

@[expose] public noncomputable section
namespace Growth.MultiplicityCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
structure Family (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E)
    (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) : Prop where
  small : ∀ a ∈ Z, ‖a‖ ≤ 1 → ‖D₁ a‖ ≤ 1
  comm : ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ b ∈ Z, ‖b‖ ≤ 1 →
    Stays U ((adjoint (D₁ b)).comp (D₁ a)) R c.δ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem impose (Z : Submodule ℝ Q) (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (a : Q)
    (u : E) (χ : Fin 4 → E) :
    ∃ Z' : Submodule ℝ Q, Z' ≤ Z ∧ finrank ℝ Z ≤ finrank ℝ Z'+4 ∧
      ∀ b ∈ Z', ∀ i, ⟪D₁ a u,D₁ b (χ i)⟫ = 0 := by
  let G : Q →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun b i => ⟪D₁ a u,D₁ b (χ i)⟫
      map_add' := by intros;funext; simp [inner_add_right]
      map_smul' := by intros;funext; simp [inner_smul_right] }
  refine ⟨Z ⊓ LinearMap.ker G,inf_le_left,?_,fun b e i => congrFun
    (show G b = 0 from e.2) i⟩
  have w := G.finrank_range_add_finrank_ker
  have v := Submodule.finrank_le (LinearMap.range G)
  rw [Module.finrank_pi,Fintype.card_fin] at v
  have l := Submodule.finrank_le (Z ⊔ LinearMap.ker G : Submodule ℝ Q)
  have t := finrank_sup_add_finrank_inf_eq Z (LinearMap.ker G)
  omega

def Limited (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q)
    (S₀ : Submodule ℝ E) (s : ℝ) :=
  ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ x ∈ S₀, ‖x‖ = 1 → ‖D₁ a x‖ ≤ s

def Large (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q)
    (S₀ : Submodule ℝ E) (s : ℝ) (a : Q) :=
  a ∈ Z ∧ ‖a‖ ≤ 1 ∧ ∃ x ∈ S₀, ‖x‖ = 1 ∧ s < ‖D₁ a x‖
end Growth.MultiplicityCut
end
@[expose] public noncomputable section
namespace Growth.MultiplicityCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem either (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q)
    (S₀ : Submodule ℝ E) (s : ℝ) (u : E) (χ : Fin 4 → E) (k : ℕ) :
    (∃ Z' : Submodule ℝ Q, Z' ≤ Z ∧ finrank ℝ Z ≤ finrank ℝ Z'+4*k ∧
      Limited D₁ Z' S₀ s) ∨
    ∃ a : Fin (k+1) → Q, (∀ i, Large D₁ Z S₀ s (a i)) ∧ ∀ i j, i < j →
      ∀ l, ⟪D₁ (a i) u,D₁ (a j) (χ l)⟫ = 0 := by
  induction k generalizing Z with
  | zero =>
    by_cases h : Limited D₁ Z S₀ s
    · exact .inl ⟨_,le_rfl,by simp,h⟩
    unfold Limited at h
    push Not at h
    obtain ⟨a,b,l,x,y,r,q⟩ := h
    exact .inr ⟨fun _ => a,fun _ => ⟨b,l,x,y,r,q⟩,by intros;omega⟩
  | succ k ih =>
    by_cases h : Limited D₁ Z S₀ s
    · exact .inl ⟨_,le_rfl,by omega,h⟩
    unfold Limited at h
    push Not at h
    obtain ⟨a,b,l,x,y,r,q⟩ := h
    obtain ⟨W,w,o,e⟩ := impose Z D₁ a u χ
    rcases ih W with ⟨Z',a',b',c'⟩|⟨v,g,f⟩
    · exact .inl ⟨Z',a'.trans w,by omega,c'⟩
    refine .inr ⟨Fin.cons a v,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact ⟨b,l,x,y,r,q⟩
      next j => exact ⟨w (g j).1,(g j).2⟩
    intro i j m
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ m).elim
    · exact e _ (g _).1
    · exact (Fin.not_lt_zero _ m).elim
    exact f _ _ (Fin.succ_lt_succ_iff.mp m)
end Growth.MultiplicityCut
end
@[expose] public noncomputable section
namespace Growth.MultiplicityCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem inject (D : ι → E →L[ℝ] F) (S₀ : Submodule ℝ E) (t : 0 ≤ δ)
    (lo : ∀ i, ∀ v ∈ S₀, ‖v‖ = 1 → Fintype.card ι * δ < ‖D i v‖^2)
    (cross : ∀ i j, i ≠ j → ∀ v ∈ S₀, ∀ w ∈ S₀, |⟪D i v,D j w⟫| ≤ δ*‖v‖*‖w‖)
    (y : ι → S₀) (e : ∑ i, D i (y i) = 0) : y = 0 := by
  by_contra h
  obtain ⟨j,o⟩ := Function.ne_iff.mp h
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun i => ‖(y i:E)‖) ⟨j,mem_univ _⟩
  have b : 0 < ‖(y i:E)‖ := (norm_pos_iff.mpr
    (show (y j:E) ≠ 0 from fun g => o (Subtype.ext g))).trans_le (m j (mem_univ _))
  have r := lo i _ (S₀.smul_mem (‖(y i:E)‖⁻¹) (y i).property) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ b.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    ←div_eq_inv_mul,lt_div_iff₀ (by positivity)] at r
  have p : ∑ a, ⟪D a (y a),D i (y i)⟫ = 0 := by
    rw [←sum_inner,e,inner_zero_left]
  rw [←add_sum_erase _ _ (mem_univ i),real_inner_self_eq_norm_sq] at p
  apply r.not_ge
  rw [mul_assoc,←abs_of_nonneg (sq_nonneg ‖D i (y i)‖),eq_neg_of_add_eq_zero_left p,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun _ => δ*‖(y i:E)‖^2) ?_).trans ?_)
  · intro a ha
    refine (cross a i (mem_erase.mp ha).1 _ (y a).property _ (y i).property).trans ?_
    rw [pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m a (mem_univ _)) t)
      (norm_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem count (D : ι → E →L[ℝ] F) (S₀ : Submodule ℝ E) (t : 0 ≤ δ)
    (lo : ∀ i, ∀ v ∈ S₀, ‖v‖ = 1 → Fintype.card ι * δ < ‖D i v‖^2)
    (cross : ∀ i j, i ≠ j → ∀ v ∈ S₀, ∀ w ∈ S₀, |⟪D i v,D j w⟫| ≤ δ*‖v‖*‖w‖) :
    Fintype.card ι * finrank ℝ S₀ ≤ finrank ℝ F := by
  let Y : (ι → S₀) →ₗ[ℝ] F :=
    { toFun := fun y => ∑ i, D i (y i)
      map_add' := by intro x y; simp [sum_add_distrib]
      map_smul' := by intro c y; simp [smul_sum] }
  have a : Function.Injective Y := by
    intro x y w
    exact sub_eq_zero.mp (inject D S₀ t lo cross (x-y)
      (show Y (x-y) = 0 by rw [map_sub,w,sub_self]))
  have g := LinearMap.finrank_le_finrank_of_injective a
  simpa only [Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using g
end Growth.MultiplicityCut
end
@[expose] public noncomputable section
namespace Growth.MultiplicityCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
omit [FiniteDimensional ℝ Q] in
theorem Family.entry (h : Family c R U D₁ Z) (a : a₀ ∈ Z) (p : ‖a₀‖ ≤ 1)
    (b₀ : a₁ ∈ Z) (q : ‖a₁‖ ≤ 1) :
    ‖(adjoint (D₁ a₁)).comp (D₁ a₀)‖ ≤ 1 := by
  apply (opNorm_comp_le ..).trans
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.small _ b₀ q)).trans (h.small _ a p)

theorem cut (h : Family c R U D₁ Z) (r : Regular c R U S₀)
    (g : 0 ≤ s) (w : 0 ≤ width c) (b₀ : (k+1)*finrank ℝ S₀ > finrank ℝ F)
    (t : ((k:ℝ)+3)*width c ≤ s^2) :
    ∃ Z' : Submodule ℝ Q, Z' ≤ Z ∧ finrank ℝ Z ≤ finrank ℝ Z'+4*k ∧ Limited D₁ Z' S₀ s := by
  obtain ⟨u,χ,_,_,y⟩ := r
  rcases either D₁ Z S₀ s u χ k with l|⟨a,p,e⟩
  · exact l
  have j (i j : Fin (k+1)) (l : i < j) (v) (hv : v ∈ S₀) (z) (hz : z ∈ S₀) :
      |⟪D₁ (a i) v,D₁ (a j) z⟫| ≤ width c*‖v‖*‖z‖ := by
    have d := (y _ (h.entry (p i).1 (p i).2.1 (p j).1 (p j).2.1)
      (h.comm _ (p i).1 (p i).2.1 _ (p j).1 (p j).2.1)).2
    simpa only [comp_apply,adjoint_inner_left] using d
      (fun q => by rw [comp_apply,adjoint_inner_left];exact e _ _ l q) _ hv _ hz
  apply (b₀.not_ge _).elim
  rw [←Fintype.card_fin (k+1)]
  apply count (fun i => D₁ (a i)) S₀ w
  · intro i v hv o
    obtain ⟨a₀,p₀,x,hx,eq,d⟩ := p i
    have z := (y _ (h.entry a₀ p₀ a₀ p₀) (h.comm _ a₀ p₀ _ a₀ p₀)).1
    have q₁ := z _ hx eq
    have q₂ := z _ hv o
    simp only [comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq] at q₁ q₂
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [(abs_le.mp q₁).2,(abs_le.mp q₂).1,t,pow_lt_pow_left₀ d g
      (by decide : (2:ℕ) ≠ 0)]
  intro i l n v hv z hz
  rcases lt_or_gt_of_ne n with m|m
  · exact j _ _ m _ hv _ hz
  rw [real_inner_comm,mul_right_comm]
  exact j _ _ m _ hz _ hv
end Growth.MultiplicityCut
end


/- Growth project. A simultaneous bound for all displacements.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SplitMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
def price (c : LeafPrices.Plan) (n : ℕ) := tolAt c (200000*(n+1))

structure Ready (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E)
    (𝒴 : Set E) (s : ℝ) (n : ℕ) : Prop where
  alpha : Alphabet R
  dim : (finrank ℝ E:ℝ) ≤ c.B
  precision : price c n ≤ 1/10^12
  pos : 0 ≤ s
  bound : ∀ x ∈ 𝒴, ‖x‖ ≤ 2
  small : ∀ P : Submodule ℝ E, finrank ℝ P ≤ 102*c.r →
    Stays U P.starProjection R (price c n) → ∀ x ∈ 𝒴, ‖P.starProjection x‖ ≤ s

def Control (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q)
    (H : Submodule ℝ E) (𝒴 : Set E) (s : ℝ) :=
  ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ x ∈ 𝒴, ‖D₁ a (H.starProjection x)‖ ≤ 3*(finrank ℝ H:ℝ)*s

def Outcome (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) (H : Submodule ℝ E)
    (𝒴 : Set E) (s : ℝ) (r k : ℕ) :=
  ∃ Z' : Submodule ℝ Q, Z' ≤ Z ∧
    finrank ℝ Z*r ≤ finrank ℝ Z'*r+4*k*finrank ℝ H ∧ Control D₁ Z' H 𝒴 s

theorem initial (c : LeafPrices.Plan) : c.δ ≤ tolAt c 100000 := by
  simpa only [tolAt,pow_zero,one_mul] using monotone c (Nat.zero_le 100000)

theorem enough (c : LeafPrices.Plan) (n : ℕ) : tolAt c 100000 ≤ price c n :=
  monotone c (by omega)

theorem advance (h : Ready c R U 𝒴 s (n+1)) :
    ∃ c' : LeafPrices.Plan, c'.r = c.r ∧ c'.B = c.B ∧ c'.δ = tolAt c 200000 ∧
      Ready c' R U 𝒴 s n := by
  have l : (c.B:ℝ)^100000 * tolAt c 200000 ≤ 1/10^12 := by
    rw [LeafPrices.advance]
    exact (monotone c (by omega : 200000 + 100000 ≤ 200000 * (n+1+1))).trans h.precision
  let b : LeafPrices.Plan := ⟨c.B,c.r,_,c.big,c.pos,ep c 200000,l⟩
  have e : price b n = price c (n+1) := by
    change (c.B:ℝ)^(200000*(n+1))*tolAt c 200000 = _
    rw [LeafPrices.advance,show 200000+200000*(n+1)=200000*(n+1+1) by omega]
    rfl
  refine ⟨b,rfl,rfl,rfl,h.alpha,h.dim,e.le.trans h.precision,h.pos,h.bound,?_⟩
  rw [e]
  exact h.small
end Growth.SplitMultiplicity
end
@[expose] public noncomputable section
namespace Growth.SplitMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ F] in
theorem limit_all (b : Limited D₁ Z S₀ s)
    (m : a₀ ∈ Z) (p : ‖a₀‖ ≤ 1) (l : u ∈ S₀) :
    ‖D₁ a₀ u‖ ≤ s*‖u‖ := by
  rcases eq_or_ne u 0 with rfl|t
  · simp
  have w := norm_pos_iff.mpr t
  have y := b a₀ m p _ (S₀.smul_mem (‖u‖⁻¹) l)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ w.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ w,mul_comm] at y
  exact y

omit [FiniteDimensional ℝ Q] in
theorem use_small (b : Family c R U D₁ Z) (h : Ready c R U 𝒴 s n)
    (u₀ : finrank ℝ H ≤ 102*c.r) (t : Stays U H.starProjection R (tolAt c 100000))
    (m : a₀ ∈ Z) (p : ‖a₀‖ ≤ 1) (l : u ∈ 𝒴) :
    ‖D₁ a₀ (H.starProjection u)‖ ≤ s := by
  refine ((D₁ a₀).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (b.small _ m p)).trans ?_)
  exact h.small H u₀ (QuietBrackets.Stays.up t (enough ..)) _ l

theorem terminate (b : Family c R U D₁ Z) (h : Ready c R U 𝒴 s n)
    (t : Stays U H.starProjection R c.δ) (r : 0 < finrank ℝ H)
    (d : (k+1)*c.r > finrank ℝ F) (θ : ((k:ℝ)+3)*width c ≤ s^2)
    (z : ∀ W : Submodule ℝ E, W ≤ H → Stays U W.starProjection R (tolAt c 100000) →
      finrank ℝ W < c.r ∨ finrank ℝ H < finrank ℝ W + c.r) :
    Outcome D₁ Z H 𝒴 s c.r k := by
  have m : 1 ≤ (finrank ℝ H:ℝ) := by exact_mod_cast r
  have g : 3*s ≤ 3*(finrank ℝ H:ℝ)*s := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) m) h.pos
  by_cases a : finrank ℝ H ≤ 102*c.r
  · refine ⟨_,le_rfl,Nat.le_add_right ..,fun _ j l _ q => ?_⟩
    exact (use_small b h a (QuietBrackets.Stays.up t (initial c)) j l q).trans
      ((by linarith only [h.pos] : s ≤ 3*s).trans g)
  obtain ⟨W,i,o,v,u₀,w⟩ := UniformLeaf.choose
    (show Leaf c R U H from ⟨h.alpha,h.dim,by omega,t,z⟩)
  obtain ⟨Z',p,q,y⟩ := MultiplicityCut.cut b v h.pos
    (by unfold width;have := rp c 1;positivity) (d.trans_le (Nat.mul_le_mul_left _ o)) θ
  have t₀ := o.trans (Submodule.finrank_mono i)
  refine ⟨Z',p,(Nat.mul_le_mul_right c.r q).trans ?_,fun a₀ j l x e => ?_⟩
  · rw [add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ t₀) _
  have e₀ := limit_all y j l (W.starProjection_apply_mem x)
  have k₀ := (W.norm_starProjection_apply_le x).trans (h.bound _ e)
  have l₀ := use_small b h (u₀.trans (Nat.mul_le_mul_right c.r (by decide))) w (p j) l e
  rw [←SplittingTimes.together i,add_apply,map_add]
  refine (norm_add_le _ _).trans (le_trans ?_ g)
  linarith only [e₀,l₀,mul_le_mul_of_nonneg_left k₀ h.pos]
end Growth.SplitMultiplicity
end
@[expose] public noncomputable section
namespace Growth.SplitMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
omit [FiniteDimensional ℝ F] in
theorem glue (u : Outcome D₁ Z S₀ 𝒴 s r k) (v : Outcome D₁ Z S₁ 𝒴 s r k)
    (e : S₀.starProjection+S₁.starProjection = H.starProjection)
    (m : finrank ℝ S₀+finrank ℝ S₁ = finrank ℝ H) :
    Outcome D₁ Z H 𝒴 s r k := by
  obtain ⟨A,a,b,d⟩ := u
  obtain ⟨B,q,l,f⟩ := v
  refine ⟨A ⊓ B,inf_le_left.trans a,?_,?_⟩
  · have t := finrank_sup_add_finrank_inf_eq A B
    have z := Submodule.finrank_mono (sup_le a q)
    have y := Nat.mul_le_mul_right r (show finrank ℝ A+finrank ℝ B ≤
      finrank ℝ Z+finrank ℝ (A ⊓ B : Submodule ℝ Q) by omega)
    rw [add_mul,add_mul] at y
    rw [←m,mul_add]
    omega
  intro x hx w v hv
  rw [←e,add_apply,map_add]
  refine (norm_add_le _ _).trans ((add_le_add (d _ hx.1 w _ hv) (f _ hx.2 w _ hv)).trans_eq ?_)
  rw [←m,Nat.cast_add]
  ring

theorem result (b : Family c R U D₁ Z) (h : Ready c R U 𝒴 s n)
    (t : Stays U H.starProjection R c.δ) (r : 0 < finrank ℝ H)
    (l : finrank ℝ H < (n+1)*c.r)
    (d : (k+1)*c.r > finrank ℝ F) (θ : ((k:ℝ)+3)*width c ≤ s^2) :
    Outcome D₁ Z H 𝒴 s c.r k := by
  induction n generalizing c H with
  | zero =>
    rw [zero_add,one_mul] at l
    exact terminate b h t r d θ (fun _ p _ => .inl ((Submodule.finrank_mono p).trans_lt l))
  | succ n ih =>
    by_cases m : ∀ W : Submodule ℝ E, W ≤ H → Stays U W.starProjection R (tolAt c 100000) →
      finrank ℝ W < c.r ∨ finrank ℝ H < finrank ℝ W + c.r
    · exact terminate b h t r d θ m
    push Not at m
    obtain ⟨W,a,v,u,y⟩ := m
    obtain ⟨c',eq,e,p,h'⟩ := advance h
    have up : c.δ + tolAt c 100000 ≤ c'.δ := by
      rw [p]
      linarith only [initial c,step c (by norm_num : (2:ℝ) ≤ 10^15)
        (by decide : 100000+1 ≤ 200000)]
    have w := ep c 100000
    have z := c.high
    have b' : Family c' R U D₁ Z := ⟨b.small,fun i j o j₀ p₀ k₀ => QuietBrackets.Stays.up
      (b.comm _ j o j₀ p₀ k₀) (by linarith only [up,w])⟩
    have h₀ := SplittingTimes.together a
    have f := Submodule.finrank_add_inf_finrank_orthogonal a
    have size := c.pos
    have θ' : ((k:ℝ)+3)*width c' ≤ s^2 := by simpa only [width,err,e] using θ
    rw [Nat.succ_mul (n+1)] at l
    rw [←eq] at d ⊢
    refine glue (ih b' h' (QuietBrackets.Stays.up v (by linarith only [up,z]))
      (by omega) (by rw [eq];omega) d θ') ?_ h₀ f
    exact ih b' h' (QuietBrackets.Stays.up (SplittingTimes.minus h₀ v t) up)
      (by omega) (by rw [eq];omega) d θ'
end Growth.SplitMultiplicity
end

/- Growth project. Cut to start the next stage.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScaleCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
theorem split {D : E →L[ℝ] E} (r₀ : adjoint D = D) (p : 0 < g) (l : ∀ v, 0 ≤ quad v D) :
    ∃ H : Submodule ℝ E, (∀ v, g*‖H.starProjection v‖^2 ≤ quad v D) ∧
      ‖D*Hᗮ.starProjection‖ ≤ (finrank ℝ E:ℝ)*g ∧
      ∀ X : E →L[ℝ] E, ‖H.starProjection*X-X*H.starProjection‖ ≤
        (finrank ℝ E:ℝ)^2*(g⁻¹*‖D*X-X*D‖) := by
  have sym : D.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪D v,w⟫ = ⟪v,D w⟫
    rw [← D.adjoint_inner_right,r₀]
  obtain ⟨b,r,h⟩ := exists_diagonal sym
  have nn (i) : 0 ≤ r i := by
    have v : 0 ≤ ⟪D (b i),b i⟫ := l _
    rwa [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one] at v
  obtain ⟨c,cp,cb,gap⟩ := empty_bin r p
  let s := univ.filter (fun i => c < r i)
  have above (i) (hi : i ∈ s) : c+g ≤ r i :=
    (gap i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
  have below (i) (hi : i ∉ s) : r i ≤ c :=
    le_of_not_gt fun x => hi (mem_filter.mpr ⟨mem_univ _,x⟩)
  have lo (i) (hi : i ∈ s) : g ≤ r i := (le_add_of_nonneg_left cp).trans (above _ hi)
  have sep : Separated s r g := by
    intro i hi j hj
    exact le_trans (by linarith [above _ hi,below _ hj] : g ≤ r i-r j) (le_abs_self _)
  refine ⟨axis b s,quad_floor h nn lo,?_,?_⟩
  · rw [Fintype.card_fin] at cb
    exact roots_low h p nn fun i hi => (below _ hi).trans cb
  intro X
  simpa only [Fintype.card_fin] using h.cut (X:=X) sep p le_rfl

def matrix (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) : E →L[ℝ] E :=
  let e := stdOrthonormalBasis ℝ Z
  ∑ i, (adjoint (D₁ (e i))).comp (D₁ (e i))

theorem sym (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) :
    adjoint (matrix D₁ Z) = matrix D₁ Z := by
  simp only [matrix,map_sum,adjoint_comp,adjoint_adjoint]

theorem energy (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) (v : E) :
    quad v (matrix D₁ Z) = ∑ i, ‖D₁ (stdOrthonormalBasis ℝ Z i) v‖^2 := by
  simp only [matrix,map_sum]
  apply sum_congr rfl
  intro i _
  let T := D₁ (stdOrthonormalBasis ℝ Z i)
  change ⟪adjoint T (T v),v⟫ = _
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem positive (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) (v : E) :
    0 ≤ quad v (matrix D₁ Z) := by
  rw [energy];positivity

theorem matrix_stays (h : Family c R U D₁ Z) :
    Stays U (matrix D₁ Z) R ((finrank ℝ Z:ℝ)*c.δ) := by
  let e := stdOrthonormalBasis ℝ Z
  intro v hv
  simp only [matrix,commError,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have y (i : Fin (finrank ℝ Z)) := h.comm _ (e i).property
    (e.orthonormal.1 i).le _ (e i).property (e.orthonormal.1 i).le v hv
  exact (sum_le_sum (s:=univ) (fun i _ => y i)).trans_eq (by simp)
end Growth.ScaleCut
end
@[expose] public noncomputable section
namespace Growth.ScaleCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
def Response (A₀ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q) (𝒴 : Set E) (t : ℝ) :=
  ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ x ∈ 𝒴, ‖A₀ a x‖ ≤ t

theorem top (h : Response D₁ Z 𝒴 t) (y : u ∈ 𝒴) :
    quad u (matrix D₁ Z) ≤ (finrank ℝ Z:ℝ)*t^2 := by
  rw [energy]
  let e := stdOrthonormalBasis ℝ Z
  exact (sum_le_sum (s:=univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h _ (e i).property (e.orthonormal.1 i).le _ y) 2).trans_eq
      (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem collect (m : a₀ ∈ Z) (p : ‖a₀‖ ≤ 1)
    (l : ∀ i, ‖D₁ (stdOrthonormalBasis ℝ Z i) u‖ ≤ t) :
    ‖D₁ a₀ u‖ ≤ (finrank ℝ Z:ℝ)*t := by
  let e := stdOrthonormalBasis ℝ Z
  let v : Z := ⟨a₀,m⟩
  have a : ∑ i, ⟪e i,v⟫ • (e i:Q) = a₀ := by
    simpa using congrArg Z.subtype (e.sum_repr' v)
  rw [←a,map_sum,sum_apply]
  refine (norm_sum_le ..).trans ?_
  apply le_trans _ (show (∑ _ : Fin (finrank ℝ Z), t) = _ from by simp).le
  refine sum_le_sum fun i _ => ?_
  rw [map_smul,smul_apply,norm_smul,Real.norm_eq_abs]
  have y := abs_real_inner_le_norm (e i) v
  rw [e.orthonormal.1,one_mul] at y
  exact (mul_le_of_le_one_left (norm_nonneg _) (y.trans p)).trans (l i)

theorem each (p : ‖matrix D₁ Z*Hᗮ.starProjection‖ ≤ g)
    (q : g ≤ s^2) (a : 0 ≤ s) (u : E) (i : Fin (finrank ℝ Z)) :
    ‖D₁ (stdOrthonormalBasis ℝ Z i) (Hᗮ.starProjection u)‖ ≤ s*‖u‖ := by
  let w := Hᗮ.starProjection u
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans (b:=quad w (matrix D₁ Z)) ?_ ?_
  · rw [energy]
    exact single_le_sum (f:=fun j => ‖D₁ (stdOrthonormalBasis ℝ Z j) w‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  change ⟪(matrix D₁ Z*Hᗮ.starProjection) u,w⟫ ≤ _
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul (((matrix D₁ Z*Hᗮ.starProjection).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (p.trans q) (norm_nonneg _)))
    (Hᗮ.norm_starProjection_apply_le _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
end Growth.ScaleCut
end
@[expose] public noncomputable section
namespace Growth.ScaleCut
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
theorem choose (h : Response D₁ Z 𝒴 t) (a : Family c R U D₁ Z)
    (p : 0 < t) (m : 10000 ≤ L₀)
    (d : (finrank ℝ E:ℝ) ≤ L₀) (k : (finrank ℝ Z:ℝ) ≤ L₀) :
    ∃ H : Submodule ℝ E, Stays U H.starProjection R (L₀^3*((t^2)⁻¹*c.δ)) ∧
      (∀ x ∈ 𝒴, ‖H.starProjection x‖ ≤ 1/100) ∧
      ∀ b ∈ Z, ‖b‖ ≤ 1 → ‖(D₁ b).comp Hᗮ.starProjection‖ ≤ L₀^4*t := by
  have l : 1 ≤ L₀ := by linarith
  have w := zero_lt_one.trans_le l
  have g : 0 < (L₀^2*t)^2 := by positivity
  obtain ⟨H,hi,lo,cs⟩ := split (sym D₁ Z) g (positive D₁ Z)
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    have r := c.high
    have y := ((matrix_stays a) _ hx).trans (mul_le_mul_of_nonneg_right k r.le)
    apply (cs (op (U x))).trans
    have f : t^2 ≤ (L₀^2*t)^2 :=
      pow_le_pow_left₀ p.le (le_mul_of_one_le_left p.le (one_le_pow₀ l)) 2
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) d 2)
      (mul_le_mul (inv_anti₀ (by positivity) f) y (norm_nonneg _) (by positivity))
      (mul_nonneg (inv_nonneg.mpr g.le) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  · intro x hx
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_left _ g
    refine (hi x).trans ((top h hx).trans ?_)
    have v := pow_le_pow_right₀ l (show 2 ≤ 4 by decide)
    have y : 10000*(finrank ℝ Z:ℝ) ≤ L₀^4 :=
      (mul_le_mul m k (Nat.cast_nonneg _) w.le).trans ((sq _).symm.le.trans v)
    exact (mul_le_mul_of_nonneg_right (by linarith only [y] :
      (finrank ℝ Z:ℝ) ≤ L₀^4*(1/100)^2) (sq_nonneg t)).trans_eq (by ring)
  intro b hb y
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [comp_apply]
  have z : (finrank ℝ E:ℝ)*(L₀^2*t)^2 ≤ (L₀^3*t)^2 :=
    (mul_le_mul_of_nonneg_right (d.trans (le_self_pow₀ l (by decide : 2 ≠ 0)))
      (sq_nonneg _)).trans_eq (by ring)
  apply (collect hb y (each lo z (by positivity : 0 ≤ L₀^3*t) x)).trans
  exact (mul_le_mul_of_nonneg_right k (by positivity)).trans_eq (by ring)
end Growth.ScaleCut
end

/- Growth project. Normalize and improve one response scale.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScaleStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
def change (c : LeafPrices.Plan) (W₀ : ℝ) : LeafPrices.Plan :=
  if h : 0 < (W₀^10000)⁻¹ ∧ (W₀^10000)⁻¹ ≤ c.δ then
    ⟨c.B,c.r,_,c.big,c.pos,h.1,(mul_le_mul_of_nonneg_left h.2 (by positivity)).trans c.tiny⟩
  else c

def normalize (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (H : Submodule ℝ E) (s : ℝ) :
    Q →ₗ[ℝ] E →L[ℝ] F where
  toFun a := s⁻¹ • (D₁ a).comp Hᗮ.starProjection
  map_add' := by intro a b;rw [map_add,add_comp,smul_add]
  map_smul' := by intro x a;simp [smul_comp,smul_comm x]

omit [FiniteDimensional ℝ Q] in
theorem Gram (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (H : Submodule ℝ E) (s : ℝ)
    (a b : Q) :
    (adjoint (normalize D₁ H s b)).comp (normalize D₁ H s a) =
      (s^2)⁻¹ • (Hᗮ.starProjection*((adjoint (D₁ b)).comp (D₁ a))*Hᗮ.starProjection) := by
  change (adjoint (s⁻¹ • (D₁ b).comp Hᗮ.starProjection)).comp
    (s⁻¹ • (D₁ a).comp Hᗮ.starProjection) = _
  rw [map_smul,adjoint_comp,proj_adj,
    smul_comp,comp_smul,smul_smul,←pow_two,inv_pow]
  rfl

omit [FiniteDimensional ℝ Q] in
theorem normal (b : Family c₀ R U D₁ Z) (w : Stays U H.starProjection R ε)
    (t : c₀.δ ≤ ε) (e : (s^2)⁻¹*(3*ε) ≤ c.δ)
    (p : 0 < s) (y : ∀ a ∈ Z, ‖a‖ ≤ 1 → ‖(D₁ a).comp Hᗮ.starProjection‖ ≤ s) :
    Family c R U (normalize D₁ H s) Z := by
  have g : Stays U Hᗮ.starProjection R ε := by
    have z : Hᗮ.starProjection = 1-H.starProjection := by
      ext x
      exact starProjection_orthogonal_val x
    intro x hx
    rw [z,commError,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_comm,
      sub_self,zero_sub,norm_neg]
    exact w x hx
  constructor
  · intro a ha qa
    change ‖s⁻¹ • (D₁ a).comp Hᗮ.starProjection‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p,mul_one]
    exact y _ ha qa
  intro i i₀ ip j j₀ jp x hx
  have z := b.entry i₀ ip j₀ jp
  have m := (b.comm _ i₀ ip _ j₀ jp x hx).trans t
  have d := Hᗮ.starProjection_norm_le
  have o := (norm_mul_le Hᗮ.starProjection ((adjoint (D₁ j)).comp (D₁ i))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) d).trans z)
  have u := commError_mul (commError_mul (g x hx) m d z) (g x hx) o d
  rw [Gram,commError,smul_mul_assoc,mul_smul_comm,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  apply le_trans _ e
  refine mul_le_mul_of_nonneg_left (u.trans (by linarith)) (by positivity)
end Growth.ScaleStep
end
@[expose] public noncomputable section
namespace Growth.ScaleStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
structure System (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E)
    (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (n k : ℕ) (L₀ W₀ : ℝ) : Prop where
  min : 10000 ≤ L₀
  order : L₀ ≤ W₀
  err : c.δ = (W₀^1000)⁻¹
  base : (c.B:ℝ) = L₀^40
  dim : 0 < finrank ℝ E
  space : (finrank ℝ E:ℝ) ≤ L₀
  parameters : (finrank ℝ Q:ℝ) ≤ L₀
  low : finrank ℝ E < (n+1)*c.r
  high : finrank ℝ F < (k+1)*c.r
  num : (k:ℝ) ≤ L₀
  raw : Family (change c W₀) R U D₁ ⊤

omit [FiniteDimensional ℝ Q] in
theorem System.weaken (a : System c R U D₁ n k L₀ W₀) :
    (change c W₀).δ = (W₀^10000)⁻¹ ∧ (change c W₀).δ ≤ (W₀^9000)⁻¹ := by
  have t := a.min.trans a.order
  have o : 1 ≤ W₀ := by linarith
  have := zero_lt_one.trans_le o
  have p : 0 < (W₀^10000)⁻¹ ∧ (W₀^10000)⁻¹ ≤ c.δ := by
    rw [a.err]
    exact ⟨by positivity,inv_anti₀ (by positivity) (pow_le_pow_right₀ o (by decide))⟩
  rw [change,dite_eq_left p]
  exact ⟨rfl,inv_anti₀ (by positivity) (pow_le_pow_right₀ o (by decide))⟩

omit [FiniteDimensional ℝ Q] in
theorem System.theta (a : System c R U D₁ n k L₀ W₀) :
    ((k:ℝ)+3)*width c ≤ ((L₀^12)⁻¹)^2 := by
  have m := a.min
  have o : 1 ≤ L₀ := by linarith
  have := zero_lt_one.trans_le o
  rw [width,LeafPrices.err,pow_one,a.base,inv_pow,←pow_mul,←mul_assoc,←div_eq_mul_inv,
    ←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have s : ((k:ℝ)+3)*32 ≤ L₀^2 := by nlinarith only [a.num,m]
  apply (mul_le_mul_of_nonneg_right s (by positivity)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ o (by decide)

omit [FiniteDimensional ℝ Q] in
theorem System.prev (a : System c R U D₁ n k L₀ W₀) (Z : Submodule ℝ Q) :
    Family (change c W₀) R U D₁ Z :=
  ⟨fun x _ => a.raw.small x (mem_top ..),fun x _ p y _ => a.raw.comm x (mem_top ..) p y (mem_top ..)⟩
end Growth.ScaleStep
end
@[expose] public noncomputable section
namespace Growth.ScaleStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
def Upper (D₁ : Q →ₗ[ℝ] E →L[ℝ] F) (Z : Submodule ℝ Q)
    (H : Submodule ℝ E) (U : Γ →* Rot E) (R : Finset Γ) (L₀ W₀ t : ℝ) :=
  Stays U H.starProjection R (W₀^9000)⁻¹ ∧
  ∀ b ∈ Z, ‖b‖ ≤ 1 → ‖(D₁ b).comp Hᗮ.starProjection‖ ≤ L₀^4*t

theorem System.upper (a : System c R U D₁ n k L₀ W₀)
    (h : Response D₁ Z 𝒴 t) (p : (W₀^200)⁻¹ ≤ t) :
    ∃ H, Upper D₁ Z H U R L₀ W₀ t ∧ ∀ x ∈ 𝒴, ‖H.starProjection x‖ ≤ 1/100 := by
  have m := a.min
  have b := a.order
  have o : 1 ≤ W₀ := by linarith
  have := zero_lt_one.trans_le o
  obtain ⟨H,u,v,w⟩ := ScaleCut.choose h (a.prev Z) (lt_of_lt_of_le (by positivity) p)
    m a.space ((Nat.cast_le.mpr (Submodule.finrank_le Z)).trans a.parameters)
  refine ⟨H,⟨QuietBrackets.Stays.up u ?_,w⟩,v⟩
  rw [a.weaken.1]
  have g : 0 < t := lt_of_lt_of_le (by positivity) p
  have l : 0 ≤ L₀ := by linarith
  have z := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) p 2)
  rw [inv_pow,inv_inv,←pow_mul] at z
  apply le_trans (mul_le_mul (pow_le_pow_left₀ l b 3)
    (mul_le_mul_of_nonneg_right z (show 0 ≤ (W₀^10000)⁻¹ by positivity))
    (by positivity) (by positivity))
  rw [←mul_assoc,←pow_add,←div_eq_mul_inv,←one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ o (by decide)

omit [FiniteDimensional ℝ Q] in
theorem System.normalize (a : System c R U D₁ n k L₀ W₀)
    (p : (W₀^200)⁻¹ ≤ t) (u : Upper D₁ Z H U R L₀ W₀ t) :
    Family c R U (normalize D₁ H (L₀^4*t)) Z := by
  have m := a.min
  have b := a.order
  have l : 1 ≤ L₀ := by linarith
  have g := zero_lt_one.trans_le l
  have o := l.trans b
  have w := g.trans_le b
  have t₀ : 0 < t := lt_of_lt_of_le (by positivity) p
  apply normal (a.prev Z) u.1 a.weaken.2 _ (by positivity) u.2
  rw [a.err]
  have y := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (p.trans (le_mul_of_one_le_left t₀.le (one_le_pow₀ l (n:=4)))) 2)
  rw [inv_pow,inv_inv,←pow_mul] at y
  apply le_trans (mul_le_mul y (mul_le_mul_of_nonneg_right
    (by linarith : 3 ≤ W₀) (show 0 ≤ (W₀^9000)⁻¹ by positivity))
    (by positivity) (by positivity))
  rw [←mul_assoc,←pow_succ,←div_eq_mul_inv,←one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ o (by decide)
end Growth.ScaleStep
end
@[expose] public noncomputable section
namespace Growth.ScaleStep
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
omit [FiniteDimensional ℝ Q] in
theorem System.return_cost (a : System c R U D₁ n k L₀ W₀) (p : (W₀^200)⁻¹ ≤ t) :
    (W₀^1000)⁻¹ + (L₀^4*t)*(3*(finrank ℝ E:ℝ)*(L₀^12)⁻¹) ≤ t/L₀ := by
  have m := a.min
  have b := a.order
  have l : 1 ≤ L₀ := by linarith
  have g := zero_lt_one.trans_le l
  have o := l.trans b
  have w := g.trans_le b
  have t₀ : 0 < t := lt_of_lt_of_le (by positivity) p
  have x : 2*L₀*(W₀^1000)⁻¹ ≤ t := by
    apply le_trans _ p
    rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith : 2 ≤ W₀) b g.le w.le) (by positivity))
    rw [←sq,←pow_add]
    exact pow_le_pow_right₀ o (by decide)
  have y : 2*L₀*((L₀^4*t)*(3*(finrank ℝ E:ℝ)*(L₀^12)⁻¹)) ≤ t := by
    have z : 6*(finrank ℝ E:ℝ) ≤ L₀^7 := by
      apply (mul_le_mul (by linarith : 6 ≤ L₀) a.space (Nat.cast_nonneg _) g.le).trans
      rw [←sq]
      exact pow_le_pow_right₀ l (by decide)
    field_simp
    linarith only [z]
  apply (le_div_iff₀ g).mpr
  linarith only [x,y]

theorem System.next (a : System c R U D₁ n k L₀ W₀)
    (p : (W₀^200)⁻¹ ≤ t) (u : Upper D₁ Z H U R L₀ W₀ t)
    (r : Ready c R U 𝒴 (L₀^12)⁻¹ n)
    (e : ∀ x ∈ 𝒴, ‖H.starProjection x‖ ≤ (W₀^1000)⁻¹) :
    ∃ Z' : Submodule ℝ Q, Z' ≤ Z ∧
      finrank ℝ Z*c.r ≤ finrank ℝ Z'*c.r+4*k*finrank ℝ E ∧ Response D₁ Z' 𝒴 (t/L₀) := by
  have ht : (⊤ : Submodule ℝ E).starProjection = 1 := by
    ext x
    exact starProjection_eq_self_iff.mpr (by simp)
  have f : Stays U (⊤ : Submodule ℝ E).starProjection R c.δ := by
    intro x _
    rw [ht,commError,one_mul,mul_one,sub_self,norm_zero]
    exact c.high.le
  obtain ⟨Z',j,l,v⟩ := result (a.normalize p u) r f (by simpa using a.dim)
    (by simpa using a.low) a.high a.theta
  rw [finrank_top] at l
  refine ⟨Z',j,l,fun q h o x y => ?_⟩
  have d := v _ h o x y
  have b := a.min
  have c₀ := a.order
  have g : 0 < L₀ := by linarith
  have w := g.trans_le c₀
  have t₀ : 0 < t := lt_of_lt_of_le (by positivity) p
  rw [ht,one_apply_eq_self,finrank_top] at d
  change ‖(L₀^4*t)⁻¹ • D₁ q (Hᗮ.starProjection x)‖ ≤ _ at d
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)] at d
  rw [←starProjection_add_starProjection_orthogonal (K:=H) x,map_add]
  refine (norm_add_le ..).trans ((add_le_add ?_ d).trans (a.return_cost p))
  exact ((D₁ q).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (a.raw.small _ (mem_top ..) o)).trans (e _ y))
end Growth.ScaleStep
end

/- Growth project. Production of small parameters by replacement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ReplacementSeries
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop} {values : Ω → Set E}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
structure Sequence (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E)
    (valid : ℕ → Ω → Prop) (values : Ω → Set E) (n m : ℕ) (L₀ W₀ : ℝ) : Prop where
  first : ∃ ω, valid 0 ω
  ready : ∀ i ≤ m, ∀ ω, valid i ω → Ready c R U (values ω) (L₀^12)⁻¹ n
  replace : ∀ i < m, ∀ ω, valid i ω → ∀ H : Submodule ℝ E,
    Stays U H.starProjection R (W₀^9000)⁻¹ →
    (∀ x ∈ values ω, ‖H.starProjection x‖ ≤ 1/100) →
    ∃ ω', valid (i+1) ω' ∧ ∀ x ∈ values ω', ‖H.starProjection x‖ ≤ (W₀^1000)⁻¹

theorem iterate (a : ScaleStep.System c R U D₁ n k L₀ W₀)
    (q : Sequence c R U valid values n m L₀ W₀) (j : ℕ) (l : j ≤ m) :
    ∃ (i : ℕ) (ω : Ω) (Z : Submodule ℝ Q), i ≤ j ∧ valid i ω ∧
      finrank ℝ Q*c.r ≤ finrank ℝ Z*c.r+j*(4*k*finrank ℝ E) ∧
      (Response D₁ Z (values ω) ((W₀^200)⁻¹) ∨
       Response D₁ Z (values ω) (2/L₀^j)) := by
  induction j with
  | zero =>
    obtain ⟨ω,v⟩ := q.first
    have p := q.ready _ l _ v
    refine ⟨0,ω,⊤,le_rfl,v,by simp,.inr ?_⟩
    rw [pow_zero,div_one]
    intro b hb y x hx
    exact ((D₁ b).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (a.raw.small _ hb y)).trans (p.bound x hx))
  | succ j ih =>
    obtain ⟨i,ω,Z,e,v,u,b⟩ := ih (by omega)
    have m₀ : finrank ℝ Q*c.r ≤ finrank ℝ Z*c.r+(j+1)*(4*k*finrank ℝ E) :=
      u.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    rcases b with b|b
    · exact ⟨i,ω,Z,by omega,v,m₀,.inl b⟩
    rcases le_total (2/L₀^j) ((W₀^200)⁻¹) with w|w
    · exact ⟨i,ω,Z,by omega,v,m₀,.inl (fun x hx p y hy => (b _ hx p _ hy).trans w)⟩
    obtain ⟨H,z,d⟩ := a.upper b w
    obtain ⟨ω',v',t⟩ := q.replace i (by omega) _ v _ z.1 d
    obtain ⟨Z',_,g,f⟩ := a.next w z (q.ready _ (by omega) _ v') t
    refine ⟨i+1,ω',Z',by omega,v',?_,.inr ?_⟩
    · rw [Nat.succ_mul]
      omega
    rw [pow_succ,←div_div]
    exact f
end Growth.ReplacementSeries
end
@[expose] public noncomputable section
namespace Growth.ReplacementSeries
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop} {values : Ω → Set E}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
theorem complete (a : ScaleStep.System c R U D₁ n k L₀ W₀)
    (q : Sequence c R U valid values n m L₀ W₀) (e : 2*W₀^200 ≤ L₀^m) :
    ∃ (i : ℕ) (ω : Ω) (Z : Submodule ℝ Q), i ≤ m ∧ valid i ω ∧
      finrank ℝ Q*c.r ≤ finrank ℝ Z*c.r+m*(4*k*finrank ℝ E) ∧
      Response D₁ Z (values ω) ((W₀^200)⁻¹) := by
  obtain ⟨i,w,Z,j,v,p,r⟩ := iterate a q m le_rfl
  refine ⟨_,_,_,j,v,p,?_⟩
  rcases r with r|r
  · exact r
  have g : 0 < L₀ := by linarith only [a.min]
  have w := g.trans_le a.order
  intro b hb y x hx
  apply (r b hb y x hx).trans
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact e

theorem burn (U : Γ →* Rot E) (l : Alphabet R) (b : Brackets σ R j k) (u : j ≤ i)
    (h : 8^q*i ≤ k) (price : (k:ℝ)*τ ≤ 1/1000)
    (p : x₀ ∈ R^i) (ne : σ x₀ ≠ 1) :
    ∃ g ∈ R^(8^q*i), σ g ≠ 1 ∧
      ∀ (W : Submodule ℝ E) (δ : ℝ), 0 ≤ δ → δ ≤ τ → Stays U W.starProjection R δ →
      ‖(op (U x₀)-1)*W.starProjection‖ ≤ 1/16 →
      ‖(op (U g)-1)*W.starProjection‖ ≤ QuietBrackets.rate q+12*(k*δ) := by
  induction q with
  | zero =>
    refine ⟨x₀,by simpa using p,ne,fun _ δ a _ _ d => d.trans ?_⟩
    exact (show (1:ℝ)/16 ≤ QuietBrackets.rate 0 by norm_num [QuietBrackets.rate]).trans (le_add_of_nonneg_right (by positivity))
  | succ q ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    obtain ⟨x,hx,nx,z⟩ := ih (by omega)
    have le : j ≤ 8^q*i := u.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have m := l.pad hx (show 8^q*i ≤ k by omega)
    obtain ⟨g,hg,ne⟩ := b x m nx x m nx
    refine ⟨_,l.pad (twist_length l hx hg hx) (by omega),ne,?_⟩
    intro W δ a e s d
    have f := z W δ a e s d
    have v := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)).trans price
    exact (s.twisted (k:=k) l le_rfl (screen W) hx hg hx (by omega) f f).trans
      (shrinks _ (by positivity) v)
end Growth.ReplacementSeries
end
@[expose] public noncomputable section
namespace Growth.ReplacementSeries
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ} {Y : E →L[ℝ] E}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop} {values : Ω → Set E}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
def Motion (U : Γ →* Rot E) (x : Γ) (H : Submodule ℝ E) :=
  ‖(op (U x)-1)*H.starProjection‖

def tests (U : Γ →* Rot E) (X R : Finset Γ) (x : Γ) (i : ℕ) : Set E :=
  {u | ∃ g ∈ X, ∃ v ∈ R^i, ∃ w : E, ‖w‖ ≤ 1 ∧
    u = (op (U (v*(g*x*g⁻¹)*v⁻¹))⁻¹-1) w}

theorem self (U : Γ →* Rot E) (x : Γ) (H : Submodule ℝ E) :
    ‖H.starProjection*(op (U x)⁻¹-1)‖ = Motion U x H := by
  rw [Motion,←adjoint.norm_map ((op (U x)-1)*H.starProjection),
    transpose_mul,proj_adj,map_sub,TransportCuts.adj_op,adj_id]

omit [FiniteDimensional ℝ E] in
theorem size (p : u ∈ tests U X R x₀ i) : ‖u‖ ≤ 2 := by
  obtain ⟨g,_,v,_,w,l,rfl⟩ := p
  exact ((op (U (v*(g*x₀*g⁻¹)*v⁻¹))⁻¹-1).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) l).trans
    (CornerBounds.crude _))

theorem detect (l : Alphabet R)
    (e : ∀ u ∈ tests U X R x₀ i, ‖H.starProjection u‖ ≤ ε)
    (p : 0 ≤ ε) (g : g₀ ∈ X) : Motion U (g₀*x₀*g₀⁻¹) H ≤ ε := by
  rw [←self]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm p
  intro v d
  change ‖H.starProjection ((op (U (g₀*x₀*g₀⁻¹))⁻¹-1) v)‖ ≤ _
  exact e _ ⟨g₀,g,1,one_mem_pow l.unit,v,d.le,by simp⟩

theorem bound (l : Alphabet R)
    (e : ∀ g ∈ X, Motion U (g*x₀*g⁻¹) H ≤ ε)
    (p : Stays U H.starProjection R δ)
    (h : u ∈ tests U X R x₀ i) : ‖H.starProjection u‖ ≤ ε+2*(i*δ) := by
  obtain ⟨g,hg,v,hv,w,d,rfl⟩ := h
  let z := v*(g*x₀*g⁻¹)*v⁻¹
  have a := CornerBounds.shift (g:=v) (e _ hg) (CornerBounds.Stays.letters p l le_rfl ((l.power _).inv _ hv) le_rfl)
  change ‖(H.starProjection*(op (U z)⁻¹-1)) w‖ ≤ _
  exact ((H.starProjection*(op (U z)⁻¹-1)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) d).trans ((self ..).le.trans a))
end Growth.ReplacementSeries
end

/- Growth project. Nested words with small response.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordReplacement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
open ReplacementSeries
variable {p q₀ : ℕ} {R₀ : Finset Γ}
def len (p q i : ℕ) := (8^q)^i*p^2
def cost (p : ℕ) := ((p:ℝ)^8)⁻¹
def chk (p : ℕ) (δ : ℝ) := (p:ℝ)⁻¹ + 12*((p^3:ℕ)*δ)
def Valid (c : LeafPrices.Plan) (X : Finset Γ) (U : Γ →* Rot E) (σ : Γ →* G)
    (p q i : ℕ) (x : Γ) :=
  x ∈ X^(len p q i) ∧ σ x ≠ 1 ∧
    Handles U X x (102*c.r:ℝ) (cost p) (p:ℝ)⁻¹ (p^3)

structure Supply (c : LeafPrices.Plan) (R X Y : Finset Γ)
    (U : Γ →* Rot E) (σ : Γ →* G)
    (p q j n m : ℕ) (L₀ W₀ : ℝ) : Prop where
  large : 0 < p
  act : Alphabet R
  first : Alphabet X
  incl : ∀ g ∈ Y, ∀ x ∈ X, g*x*g⁻¹ ∈ R
  reduce : Initial U σ X p (102*c.r:ℝ)
  br : Brackets σ X j (p^3)
  begin_le : j ≤ p^2
  steps : (8^q)^m ≤ p
  long : (p^3:ℕ) * cost p ≤ (1:ℝ)/1000
  quiet : chk p (cost p) ≤ 1/16
  reset : QuietBrackets.rate q ≤ (p:ℝ)⁻¹
  small : price c n ≤ 1/10^12
  start : price c n ≤ cost p
  stay : (W₀^9000)⁻¹ ≤ cost p
  light : chk p (price c n) + 2*((p^4:ℕ)*price c n) ≤ (L₀^12)⁻¹
  finish : QuietBrackets.rate q + 12*((p^3:ℕ)*(W₀^9000)⁻¹) +
    2*((p^4:ℕ)*(W₀^9000)⁻¹) ≤ (W₀^1000)⁻¹
  rounds : 2*W₀^200 ≤ L₀^m

theorem length (h : Supply c R X Y U σ p q j n m L₀ W₀) (l : i ≤ m) :
    len p q i ≤ p^3 := by
  rw [len,show p^3=p*p^2 by ring]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by positivity) l).trans h.steps)

theorem first (h : Supply c R X Y U σ p q j n m L₀ W₀) :
    ∃ x, Valid c X U σ p q 0 x := by
  obtain ⟨x,w,v,e⟩ := h.reduce
  refine ⟨x,by simpa [len] using w,v,?_⟩
  intro P δ d a b s
  exact (e _ d (QuietBrackets.Stays.up s b)).trans (le_add_of_nonneg_right (by positivity))

theorem apply_test (h : Supply c R X Y U σ p q j n m L₀ W₀)
    (f : Valid c X U σ p q i x₀)
    (g : (finrank ℝ H:ℝ) ≤ 102*c.r) (d : Stays U H.starProjection R (price c n))
    (v : u ∈ tests U Y R x₀ (p^4)) : ‖H.starProjection u‖ ≤ (L₀^12)⁻¹ := by
  apply le_trans _ h.light
  exact ReplacementSeries.bound h.act (fun a b => f.2.2.change g (ep ..).le h.start
    (fun x hx => d _ (h.incl _ b x hx))) d v
end Growth.WordReplacement
end
@[expose] public noncomputable section
namespace Growth.WordReplacement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
open ReplacementSeries
variable {p q₀ : ℕ} {R₀ : Finset Γ}
theorem next (h : Supply c R X Y U σ p q j n m L₀ W₀)
    (a : i < m) (f : Valid c X U σ p q i x₀)
    (d : Stays U H.starProjection R (W₀^9000)⁻¹)
    (v : ∀ u ∈ tests U Y R x₀ (p^4), ‖H.starProjection u‖ ≤ 1/100) :
    ∃ x, Valid c X U σ p q (i+1) x ∧
      ∀ u ∈ tests U Y R x (p^4), ‖H.starProjection u‖ ≤ (W₀^1000)⁻¹ := by
  have le : j ≤ len p q i := h.begin_le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have eq : len p q (i+1) = 8^q*len p q i := by rw [len,len,pow_succ',mul_assoc]
  have fit := length h a
  rw [eq] at fit
  obtain ⟨x,r,t,z⟩ := ReplacementSeries.burn U h.first h.br le fit h.long f.1 f.2.1
  refine ⟨x,⟨by rwa [eq],t,?_⟩,?_⟩
  · intro W δ w g b l
    have small := f.2.2 W δ w g b l
    have rate : ‖(op (U x₀)-1)*W.starProjection‖ ≤ 1/16 :=
      small.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 12))).trans h.quiet)
    exact (z W δ g b l rate).trans (add_le_add h.reset le_rfl)
  intro u y
  apply le_trans _ h.finish
  apply ReplacementSeries.bound h.act _ d y
  intro g hg
  have e := ReplacementSeries.detect h.act v (by norm_num) hg
  have l : Stays U (frame U g H).starProjection X (W₀^9000)⁻¹ := by
    intro s hs
    rw [pull,QuietBrackets.move]
    exact d _ (h.incl _ hg s hs)
  have w : 0 ≤ (W₀^9000)⁻¹ := by positivity
  have u₀ := z (frame U g H) _ w h.stay l
  rw [pull,QuietBrackets.action,QuietBrackets.action] at u₀
  exact u₀ (e.trans (by norm_num))
end Growth.WordReplacement
end
@[expose] public noncomputable section
namespace Growth.WordReplacement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
open UniformLeaf
variable {Z : Submodule ℝ Q} {D₁ : Q →ₗ[ℝ] E →L[ℝ] F} {a₀ a₁ : Q}
  {χ : Fin 4 → E} {ι : Type} [Fintype ι] {s : ℝ}
open MultiplicityCut
variable {𝒴 : Set E} {Z' Z₁ Z₂ : Submodule ℝ Q}
open MeanAction BottomTrace
variable {A₀ : Q →ₗ[ℝ] E →L[ℝ] F} {L₀ W₀ t g : ℝ}
open ScaleCut SplitMultiplicity
variable {c₀ : LeafPrices.Plan} {s₀ : ℝ}
open ScaleStep
variable {Ω : Type} {valid : ℕ → Ω → Prop}
  {m m₀ : ℕ} {ω : Ω}
open QuietBrackets ShortNormalTests MatrixDetection
open scoped commutatorElement
variable {x₀ y₀ g₀ : Γ} {q j₀ i₀ β : ℕ}
open ReplacementSeries
variable {p q₀ : ℕ} {R₀ : Finset Γ}
omit [FiniteDimensional ℝ Q] in
theorem system (a : ScaleStep.System c R U D₁ n k L₀ W₀)
    (h : Supply c R X Y U σ p q j n m L₀ W₀) :
    ReplacementSeries.Sequence c R U (Valid c X U σ p q) (fun x => tests U Y R x (p^4)) n m L₀ W₀ := by
  have r : 1 ≤ L₀ := by linarith only [a.min]
  have u : 0 < L₀ := zero_lt_one.trans_le r
  refine ⟨first h,?_,fun _ v _ s _ d y => next h v s d y⟩
  intro i _ x z
  refine ⟨h.act,?_,h.small,by positivity,fun _ w => ReplacementSeries.size w,?_⟩
  · rw [a.base]
    exact a.space.trans (le_self_pow₀ r (by decide))
  intro P b y _ e
  exact apply_test h z (by exact_mod_cast b) y e

theorem values (a : ScaleStep.System c R U D₁ n k L₀ W₀)
    (h : Supply c R X Y U σ p q j n m L₀ W₀) :
    ∃ x ∈ X^(p^3), σ x ≠ 1 ∧ ∃ Z : Submodule ℝ Q,
      finrank ℝ Q*c.r ≤ finrank ℝ Z*c.r+m*(4*k*finrank ℝ E) ∧
      Response D₁ Z (tests U Y R x (p^4)) ((W₀^200)⁻¹) := by
  obtain ⟨i,x,Z,u,v,f,o⟩ := complete a (system a h) h.rounds
  exact ⟨x,h.first.pad v.1 (length h u),v.2.1,Z,f,o⟩
end Growth.WordReplacement
end

/- Growth project. Testing frame jumps against the replacement word.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
structure Limits (c : LeafPrices.Plan) (d n k : ℕ) (L₀ W₀ : ℝ) (D : ℕ) : Prop where
  min : 10000 ≤ L₀
  order : L₀ ≤ W₀
  err : c.δ = (W₀^1000)⁻¹
  base : (c.B:ℝ) = L₀^40
  dim : 0 < d
  space : (d:ℝ) ≤ L₀
  low : d < (n+1)*c.r
  high : log D < (1000*log (W₀^100))*(((k+1)*c.r:ℕ):ℝ)
  num : (k:ℝ) ≤ L₀

theorem system (h : Limits c (finrank ℝ E) n k L₀ W₀ D₀.card)
    (e : Corrected R U C P W₀ ρ)
    (r : (1000*log (W₀^100))*finrank ℝ P ≤ log D₀.card) :
    ScaleStep.System (F:=↥P) (Q:=E) c R U (cols P) n k L₀ W₀ := by
  have t := h.min.trans h.order
  have o : 1 ≤ W₀ := by linarith only [t]
  have := zero_lt_one.trans_le o
  refine ⟨h.min,h.order,h.err,h.base,h.dim,h.space,h.space,h.low,?_,h.num,
    fun a _ l => (size_col P a).trans l,?_⟩
  · by_contra! f
    have d : 0 ≤ 1000*log (W₀^100) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ o))
    exact (not_le_of_gt (r.trans_lt h.high))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast f) d)
  intro a _ l b _ u g m
  have p : 0 < (W₀^10000)⁻¹ ∧ (W₀^10000)⁻¹ ≤ c.δ := by
    rw [h.err]
    exact ⟨by positivity,inv_anti₀ (by positivity) (pow_le_pow_right₀ o (by decide))⟩
  rw [ScaleStep.change,dite_eq_left p]
  exact (FrameRows.error (e.comm g m) l u).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ o (by decide : 10000 ≤ 44000)))
end Growth.FrameMultiplicity
end
@[expose] public noncomputable section
namespace Growth.FrameMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
omit [FiniteDimensional ℝ E] in
theorem half_test (t : 0 ≤ s)
    (f : ∀ w : E, ‖w‖ ≤ 1/2 → |⟪x,w⟫| ≤ s) : ‖x‖ ≤ 2*s := by
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [←h];positivity
  have k : ‖(2*‖x‖)⁻¹ • x‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have a := f _ k
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at a
  apply (mul_le_mul_iff_left₀ h).mp
  linarith only [a]

theorem test_le (b : ‖z‖ ≤ W₀) (l : ‖Pᗮ.starProjection z‖ ≤ (W₀^4400)⁻¹)
    (o : 4 ≤ W₀) (d : ‖a‖ ≤ 1)
    (p : ∀ w : E, ‖w‖ ≤ 1 → ‖cols P a ((op O⁻¹-1) w)‖ ≤ (W₀^200)⁻¹) :
    ‖(op O-1) (mat z a)‖ ≤ (W₀^198)⁻¹ := by
  have h : 1 ≤ W₀ := (by norm_num : (1:ℝ) ≤ 4).trans o
  have := zero_lt_one.trans_le h
  have u : 2*(W₀*(W₀^200)⁻¹+(W₀^4400)⁻¹) ≤ (W₀^198)⁻¹ := by
    have r : (W₀^4400)⁻¹ ≤ W₀*(W₀^200)⁻¹ :=
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by decide : 200 ≤ 4400))).trans
        (le_mul_of_one_le_left (by positivity) h)
    calc
      _ ≤ 4*W₀*(W₀^200)⁻¹ := by linarith only [r]
      _ ≤ _ := by
        rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
        calc
          _ ≤ W₀*W₀*W₀^198 := by gcongr
          _ = _ := by rw [←pow_two,←pow_add]
  apply le_trans _ u
  apply half_test (by positivity)
  intro w q
  rw [←adjoint_inner_right,map_sub,TransportCuts.adj_op,adj_id]
  have e : ‖(op O⁻¹-1) w‖ ≤ 1 :=
    ((op O⁻¹-1).le_opNorm w).trans
      ((mul_le_mul (CornerBounds.crude _) q (norm_nonneg _) (by norm_num)).trans (by norm_num))
  exact (evaluation l (p w (q.trans (by norm_num))) d e).trans
    (add_le_add (mul_le_mul_of_nonneg_right b (by positivity)) le_rfl)
end Growth.FrameMultiplicity
end
@[expose] public noncomputable section
namespace Growth.FrameMultiplicity
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
def Small (R : Finset Γ) (U : Γ →* Rot E) (x : Γ) (i : ℕ) (u : E) (s : ℝ) :=
  ∀ v ∈ R^i, ∀ y ∈ R,
    ‖(op (U (v*x*v⁻¹))-1) ((op (U y)-1) u)‖ ≤ s

theorem apply_test (e : Corrected R U C P W₀ ρ)
    (p : Response (F:=↥P) (Q:=E) (cols P) Z (ReplacementSeries.tests U Y R x₀ i) (W₀^200)⁻¹)
    (o : 4 ≤ W₀) (t : 0 < ρ)
    (l : a ∈ Z) (d : ‖a‖ ≤ 1) (g₀ : g ∈ Y) :
    Small R U (g*x₀*g⁻¹) i (C a) (ρ*(W₀^198)⁻¹) := by
  intro v m y q
  have r := test_le (O:=U (v*(g*x₀*g⁻¹)*v⁻¹)) (e.bound y q) (e.move y q) o d
    (fun w hw => p a l d _ ⟨g,g₀,v,m,w,hw,rfl⟩)
  change ‖(op (U (v*(g*x₀*g⁻¹)*v⁻¹))-1) (((op (U y)-1)*C) a)‖ ≤ _
  rw [←jump_mat U C t,smul_apply,map_smul,norm_smul,
    Real.norm_of_nonneg t.le]
  exact mul_le_mul_of_nonneg_left r t.le

theorem choose (h : Bank R U π D₀ K W₀ ρ)
    (v : Limits c (finrank ℝ E) n k L₀ W₀ D₀.card)
    (f : Supply c R X Y U σ p q j n m L₀ W₀)
    (a : ‖A‖ ≤ 2) (l : ∀ y ∈ R, ‖(op (U y)-1)*A‖ ≤ ρ) :
    ∃ C : E →L[ℝ] E, ‖C-A‖ ≤ ρ*W₀^3002000 ∧
      ∃ x ∈ X^(p^3), σ x ≠ 1 ∧ ∃ Z : Submodule ℝ E,
        finrank ℝ E*c.r ≤ finrank ℝ Z*c.r+m*(4*k*finrank ℝ E) ∧
        ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ g ∈ Y,
          Small R U (g*x*g⁻¹) (p^4) (C a) (ρ*(W₀^198)⁻¹) := by
  obtain ⟨C,r,P,e,u⟩ := correct h a l
  obtain ⟨x,i,t,Z,w,b⟩ := WordReplacement.values (F:=↥P) (Q:=E) (D₁:=cols P) (FrameMultiplicity.system v e u) f
  exact ⟨C,r,x,i,t,Z,w,fun _ l p _ g => FrameMultiplicity.apply_test e b
    ((by norm_num : (4:ℝ) ≤ 30000).trans h.large) h.pos l p g⟩
end Growth.FrameMultiplicity
end

/- Growth project. A single conjugate bracket improves the frame.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameImprovement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
omit [FiniteDimensional ℝ E] in
theorem double (U : Γ →* Rot E) (x y : Γ) (u : E) :
    U x (U y u) = U (x*y) u := by rw [map_mul];rfl

omit [FiniteDimensional ℝ E] in
theorem extend (l : Alphabet R) (u₀ : Small R U x₀ k u s)
    (a : v ∈ R^j) (b : y₀ ∈ R^i) (e : i+j ≤ k) :
    ‖(op (U (v*x₀*v⁻¹))-1) ((op (U y₀)-1) u)‖ ≤ i*s := by
  induction i generalizing j y₀ v with
  | zero =>
    rw [pow_zero,Finset.mem_one] at b
    simp [b]
  | succ i ih =>
    rw [pow_succ'] at b
    obtain ⟨h,r,y,t,rfl⟩ := mem_mul.mp b
    have p := u₀ v (l.pad a (by omega)) h r
    have q := ih (show h⁻¹*v ∈ R^(j+1) by
      rw [pow_succ'];exact mem_mul.mpr ⟨_,l.inv h r,_,a,rfl⟩) t (by omega)
    let z := v*x₀*v⁻¹
    have f : (op (U z)-1) ((op (U (h*y))-1) u) =
        (op (U z)-1) ((op (U h)-1) u) +
          U h ((op (U (h⁻¹*v*x₀*(h⁻¹*v)⁻¹))-1) ((op (U y)-1) u)) := by
      rw [show h⁻¹*v*x₀*(h⁻¹*v)⁻¹ = h⁻¹*z*h by unfold z;group]
      change U z (U (h*y) u-u)-(U (h*y) u-u) =
        U z (U h u-u)-(U h u-u) + U h (U (h⁻¹*z*h) (U y u-u)-(U y u-u))
      rw [map_sub (U h) (U (h⁻¹*z*h) _),double U h,show h*(h⁻¹*z*h)=z*h by group]
      simp only [map_sub,double,mul_assoc]
      abel
    rw [f]
    apply (norm_add_le ..).trans
    rw [LinearIsometryEquiv.norm_map,Nat.cast_succ,add_mul,one_mul,add_comm (↑i*s)]
    exact add_le_add p q
end Growth.FrameImprovement
end
@[expose] public noncomputable section
namespace Growth.FrameImprovement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
omit [FiniteDimensional ℝ E] in
theorem swap (U : Γ →* Rot E) (x y : Γ) (u : E) :
    ‖(op (U (twist x y))-1) u‖ ≤
      ‖(op (U x)-1) ((op (U y)-1) u)‖ + ‖(op (U y)-1) ((op (U x)-1) u)‖ := by
  rw [←(U (y*x)).norm_map]
  have f : U (y*x) ((op (U (twist x y))-1) u) =
      (op (U x)-1) ((op (U y)-1) u) - (op (U y)-1) ((op (U x)-1) u) := by
    change U (y*x) (U (twist x y) u-u) =
      (U x (U y u-u)-(U y u-u)) - (U y (U x u-u)-(U x u-u))
    rw [map_sub,double,
      show y*x*twist x y = x*y by unfold twist;group]
    simp only [map_sub,double]
    abel
  rw [f]
  exact norm_sub_le ..

omit [FiniteDimensional ℝ E] in
theorem bracket (l : Alphabet R) (u₀ : Small R U x₀ k u s)
    (a : x₀ ∈ R^i) (b : w ∈ R^j) (e : 4*(i+j) ≤ k) :
    ‖(op (U (twist x₀ (w*x₀*w⁻¹)))-1) u‖ ≤ (2*((i:ℝ)+j))*s := by
  have f := extend l u₀ (show (1:Γ) ∈ R^0 by simp) (spin_length l b a) (by omega)
  simp only [one_mul,inv_one,mul_one] at f
  refine (swap ..).trans ((add_le_add f (extend l u₀ b a (by omega))).trans_eq ?_)
  push_cast
  ring

theorem include_pow (h : ∀ g ∈ Y, ∀ x ∈ X, g*x*g⁻¹ ∈ R)
    (a : g ∈ Y) (b : x₀ ∈ X^i) : g*x₀*g⁻¹ ∈ R^i := by
  induction i generalizing x₀ with
  | zero =>
    rw [pow_zero,Finset.mem_one] at b
    simp [b]
  | succ i ih =>
    rw [pow_succ] at b ⊢
    obtain ⟨u,d,w,f,rfl⟩ := mem_mul.mp b
    exact mem_mul.mpr ⟨_,ih d,_,h g a w f,by simp [mul_assoc]⟩
end Growth.FrameImprovement
end
@[expose] public noncomputable section
namespace Growth.FrameImprovement
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
theorem improve (h : Bank R U π D₀ K W₀ ρ)
    (v : Limits c (finrank ℝ E) n k L₀ W₀ D₀.card)
    (f : Supply c R X Y U σ p q j n m L₀ W₀)
    (o : 8 ≤ p) (r : (p:ℝ)^4 ≤ W₀)
    (a : ‖A‖ ≤ 2) (l : ∀ y ∈ R, ‖(op (U y)-1)*A‖ ≤ ρ) :
    ∃ C : E →L[ℝ] E, ‖C-A‖ ≤ ρ*W₀^3002000 ∧
      ∃ x ∈ X^(p^4), σ x ≠ 1 ∧ ∃ Z : Submodule ℝ E,
        finrank ℝ E*c.r ≤ finrank ℝ Z*c.r+m*(4*k*finrank ℝ E) ∧
        ∀ a ∈ Z, ‖a‖ ≤ 1 → ∀ g ∈ Y,
          ‖(op (U (g*x*g⁻¹))-1) (C a)‖ ≤ ρ*(W₀^180)⁻¹ := by
  obtain ⟨C,t,x,b,w,Z,z,u⟩ := FrameMultiplicity.choose h v f a l
  obtain ⟨y,d,e⟩ := f.br x b w x b w
  have j₀ : j ≤ p^3 := f.begin_le.trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have j₁ : 4*(p^3+j) ≤ p^4 := by
    have y := Nat.mul_le_mul_left (p^3) o
    rw [pow_succ p 3]
    omega
  refine ⟨C,t,_,f.first.pad (twist_length f.first b d b) j₁,e,Z,z,?_⟩
  intro a ha na g hg
  have y₀ := include_pow f.incl hg d
  have x₁ := include_pow f.incl hg b
  have t₀ := bracket f.act (u a ha na g hg) x₁ y₀ j₁
  rw [show g*twist x (y*x*y⁻¹)*g⁻¹ =
    twist (g*x*g⁻¹) (g*y*g⁻¹*(g*x*g⁻¹)*(g*y*g⁻¹)⁻¹) by unfold twist;group]
  apply t₀.trans
  have p₀ := h.pos
  have q := h.base.1
  have := zero_lt_one.trans_le q
  have y₁ : 2*((p^3:ℕ)+(j:ℝ)) ≤ W₀ := by
    apply le_trans _ r
    exact_mod_cast (by omega : 2*(p^3+j) ≤ p^4)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ p₀.le
  rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right y₁ (by positivity)).trans
    (by rw [←pow_succ'];exact pow_le_pow_right₀ q (by decide))
end Growth.FrameImprovement
end

/- Growth project. Carrying a partially defined near-isometry through one improvement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameSpace
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
def Quiet (R : Finset Γ) (U : Γ →* Rot E) (B : Submodule ℝ E) (ρ : ℝ) : Prop :=
  ∀ y ∈ R, ‖(op (U y)-1)*B.starProjection‖ ≤ ρ

structure Fit (R : Finset Γ) (U : Γ →* Rot E) (A : E →L[ℝ] E)
    (B : Submodule ℝ E) (ε ρ : ℝ) : Prop where
  pos : 0 ≤ ε
  dev : ∀ b ∈ B, ‖A b-b‖ ≤ ε*‖b‖
  move : ∀ y ∈ R, ∀ b ∈ B, ‖(op (U y)-1) (A b)‖ ≤ ρ*‖b‖

theorem Quiet.on (h : Quiet R U B ρ) (x : g ∈ R) (l : b ∈ B) :
    ‖(op (U g)-1) b‖ ≤ ρ*‖b‖ := by
  have t := ((op (U g)-1)*B.starProjection).le_of_opNorm_le (h g x) b
  rwa [mul_apply_eq_comp,starProjection_eq_self_iff.mpr l] at t

theorem Quiet.first (h : Quiet R U B ρ) : Fit R U 1 B 0 ρ := by
  refine ⟨le_rfl,fun _ _ => by simp,fun _ m _ e => h.on m e⟩

theorem quiet (q : 0 ≤ ρ)
    (e : ∀ g ∈ R, ∀ b ∈ B, ‖(op (U g)-1) b‖ ≤ ρ*‖b‖) : Quiet R U B ρ := by
  intro g m
  apply opNorm_le_bound _ q
  intro x
  exact (e g m _ (B.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (B.norm_starProjection_apply_le x) q)

theorem Fit.input (f : Fit R U A B ε ρ) (u : ε ≤ 1) (p : 0 < ρ) :
    ‖A*B.starProjection‖ ≤ 2 ∧ ∀ g ∈ R, ‖(op (U g)-1)*(A*B.starProjection)‖ ≤ ρ := by
  constructor
  · apply opNorm_le_bound _ (by norm_num)
    intro x
    let b := B.starProjection x
    have l := B.starProjection_apply_mem x
    change ‖A b‖ ≤ _
    have y := (f.dev b l).trans (mul_le_mul_of_nonneg_right u (norm_nonneg b))
    have z : ‖b‖ ≤ ‖x‖ := B.norm_starProjection_apply_le x
    linarith only [y,z,norm_sub_norm_le (A b) b]
  intro g e
  apply opNorm_le_bound _ p.le
  intro x
  exact (f.move g e _ (B.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (B.norm_starProjection_apply_le x) p.le)

theorem Fit.next (f : Fit R U A B ε ρ)
    (d : ‖C-A*B.starProjection‖ ≤ δ) (t : 0 ≤ τ)
    (l : ∀ b ∈ Z, ‖b‖ ≤ 1 → ∀ g ∈ X, ‖(op (U g)-1) (C b)‖ ≤ τ) :
    Fit X U C (B ⊓ Z) (ε+δ) τ := by
  refine ⟨add_nonneg f.pos ((norm_nonneg _).trans d),?_,?_⟩
  · intro b hb
    have e := (C-A*B.starProjection).le_of_opNorm_le d b
    rw [sub_apply,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hb.1] at e
    rw [add_mul,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub (C b) (A b) b).trans
      (add_le_add e (f.dev b hb.1))
  intro g m b hb
  have r : ‖((op (U g)-1)*C)*Z.starProjection‖ ≤ τ := by
    apply opNorm_le_of_unit_norm t
    intro x q
    exact l _ (Z.starProjection_apply_mem x)
      ((Z.norm_starProjection_apply_le x).trans q.le) g m
  have e := (((op (U g)-1)*C)*Z.starProjection).le_of_opNorm_le r b
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hb.2] at e
  exact e
end Growth.FrameSpace
end
@[expose] public noncomputable section
namespace Growth.FrameSpace
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
def output (A : E →L[ℝ] E) (B : Submodule ℝ E) := B.map A.toLinearMap

theorem Fit.result (f : Fit R U A B ε ρ) (u : ε ≤ 1/4) (q : 0 ≤ ρ) :
    Quiet R U (output A B) (2*ρ) := by
  apply quiet (by positivity)
  rintro g m _ ⟨b,h,rfl⟩
  change ‖(op (U g)-1) (A b)‖ ≤ 2*ρ*‖A b‖
  apply (f.move g m b h).trans
  rw [mul_comm (2:ℝ) ρ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ q
  have a := (f.dev b h).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  linarith only [a,norm_sub_norm_le b (A b),norm_sub_rev b (A b),norm_nonneg b]

theorem Fit.separate (f : Fit R U A B ε ρ) (u : ε ≤ 1/4) (h : H ≤ (output A B)ᗮ)
    (l : b ∈ B) (r : a ∈ H) : ‖b‖ ≤ 2*‖b+a‖ ∧ ‖a‖ ≤ 3*‖b+a‖ := by
  have v := (f.dev b l).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  have y : A b ∈ output A B := ⟨b,l,rfl⟩
  have p := (output A B).norm_starProjection_apply_le (A b+a)
  have e := starProjection_add_starProjection_orthogonal (K:=output A B) a
  rw [starProjection_eq_self_iff.mpr (h r),add_eq_right] at e
  rw [map_add,starProjection_eq_self_iff.mpr y,e,add_zero] at p
  have q : ‖b‖ ≤ 2*‖b+a‖ := by
    have t := norm_sub_norm_le (A b+a) (b+a)
    rw [add_sub_add_right_eq_sub] at t
    linarith only [norm_sub_norm_le b (A b),norm_sub_rev b (A b),p,t,v]
  have t := norm_sub_le (b+a) b
  rw [add_sub_cancel_left] at t
  exact ⟨q,by linarith only [q,t]⟩

theorem Fit.merge (f : Fit R U A B ε ρ) (u : ε ≤ 1/4) (h : H ≤ (output A B)ᗮ)
    (l : Quiet X U B η) (r : Quiet X U H θ)
    (e : 0 ≤ η) (p : 0 ≤ θ) (t : 2*η+3*θ ≤ τ) :
    Quiet X U (B ⊔ H) τ ∧
      finrank ℝ (B ⊔ H : Submodule ℝ E) = finrank ℝ B+finrank ℝ H := by
  constructor
  · apply quiet ((by positivity : 0 ≤ 2*η+3*θ).trans t)
    intro g m b j
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp j
    obtain ⟨s,d⟩ := f.separate u h hx hy
    rw [map_add]
    refine (norm_add_le ..).trans ((add_le_add (l.on m hx) (r.on m hy)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left s e,mul_le_mul_of_nonneg_left d p,
      mul_le_mul_of_nonneg_right t (norm_nonneg (x+y))]
  have j : (B ⊓ H : Submodule ℝ E) = ⊥ := by
    apply eq_bot_iff.mpr
    intro b hb
    have q := (f.separate u h hb.1 (H.neg_mem hb.2)).1
    simpa using q
  have a := finrank_sup_add_finrank_inf_eq B H
  rwa [j,finrank_bot,add_zero] at a
end Growth.FrameSpace
end
@[expose] public noncomputable section
namespace Growth.FrameSpace
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
theorem step (h : Bank R U π D₀ K W₀ ρ)
    (v : Limits c (finrank ℝ E) n k L₀ W₀ D₀.card)
    (f : Supply c R X Y U σ p q j n m L₀ W₀)
    (o : 8 ≤ p) (r : (p:ℝ)^4 ≤ W₀)
    (a : Fit R U A B ε ρ) (l : ε ≤ 1) :
    ∃ x ∈ X^(p^4), σ x ≠ 1 ∧ ∃ (C : E →L[ℝ] E) (B' : Submodule ℝ E), B' ≤ B ∧
      finrank ℝ B*c.r ≤ finrank ℝ B'*c.r+m*(4*k*finrank ℝ E) ∧
      Fit (Y.image (fun g => g*x*g⁻¹)) U C B' (ε+ρ*W₀^3002000) (ρ*(W₀^180)⁻¹) := by
  obtain ⟨j₀,j₁⟩ := a.input l h.pos
  obtain ⟨C,e,x,u,y,Z,z,b⟩ := improve h v f o r j₀ j₁
  refine ⟨x,u,y,C,B ⊓ Z,inf_le_left,?_,?_⟩
  · have s := finrank_sup_add_finrank_inf_eq B Z
    have t := Submodule.finrank_le (B ⊔ Z : Submodule ℝ E)
    have w := Nat.mul_le_mul_right c.r (show finrank ℝ B + finrank ℝ Z ≤
      finrank ℝ E + finrank ℝ (B ⊓ Z : Submodule ℝ E) by omega)
    rw [add_mul,add_mul] at w
    omega
  have p₀ := h.pos
  have u₀ := zero_lt_one.trans_le h.base.1
  refine a.next e (by positivity) ?_
  intro a m t g k
  obtain ⟨g,l,rfl⟩ := Finset.mem_image.mp k
  exact b _ m t g l
end Growth.FrameSpace
end
