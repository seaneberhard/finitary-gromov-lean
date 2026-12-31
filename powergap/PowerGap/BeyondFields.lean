/- Growth project. Approximate centrality by successive midpoints.
   Apache-2.0. -/
module
public import PowerGap.BeyondRecords
public import PowerGap.PlaneBlend
public import PowerGap.RestrictedTrace
public import PowerGap.FrontShieldField
public import PowerGap.PlaneCut

@[expose] public noncomputable section
namespace Growth.UnitMeans
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
def ClosedUnder (p : (E →L[ℝ] E) → Prop) :=
  ∀ A B, p A → p B → p (blend A B)

def Mean (U : Γ →* Rot E) (D : Finset Γ) (n : ℕ) (N M : E →L[ℝ] E) :=
  ∀ p, ClosedUnder p → (∀ g ∈ D^n, p (turn (U g) N)) → p M

omit [FiniteDimensional ℝ E] in
theorem begin_mean (U : Γ →* Rot E) (D : Finset Γ) (N : E →L[ℝ] E) :
    Mean U D 0 N N := by
  intro p _ h
  have y := h 1 (by rw [pow_zero];exact Finset.mem_one.mpr rfl)
  simpa only [map_one,turn,inv_one,one_mul,mul_one] using y

omit [FiniteDimensional ℝ E] in
theorem Mean.advance (e : Mean U X n N₀ M₀) (d : Alphabet X)
    (u : g₀ ∈ X) : Mean U X (n+1) N₀ (blend (turn (U g₀) M₀) M₀) := by
  intro p s h
  refine s _ _ (e (fun M => p (turn (U g₀) M)) ?_ ?_)
    (e p s (fun g l => h _ (d.pad l (by omega))))
  · intro A B a b
    have z : turn (U g₀) (blend A B) = blend (turn (U g₀) A) (turn (U g₀) B) := by
      rw [blend,turn,turn,turn,blend,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    exact (congrArg p z).mpr (s _ _ a b)
  intro g l
  have y := h (g₀*g) (by rw [pow_succ'];exact mem_mul.mpr ⟨_,u,_,l,rfl⟩)
  rw [map_mul,←turn_comp] at y
  exact y

omit [FiniteDimensional ℝ E] in
theorem Mean.long (e : Mean U X n N₀ M₀) (d : Alphabet X)
    (u : n ≤ k) : Mean U X k N₀ M₀ :=
  fun p s h => e p s (fun _ a => h _ (d.pad a u))

theorem average [Nontrivial E] (U : Γ →* Rot E) (d : Alphabet X)
    (s : ‖N₀‖ ≤ 1) (q : 0 ≤ δ) (price : (finrank ℝ E:ℝ) < n * (δ^2/4)) :
    ∃ M, Mean U X n N₀ M ∧ Stays U M X δ := by
  by_contra! bad
  have build (k : ℕ) (u : k ≤ n) :
      ∃ M, Mean U X k N₀ M ∧ ‖vec M‖^2+k*(δ^2/4) ≤ (finrank ℝ E:ℝ) := by
    induction k with
    | zero =>
      refine ⟨N₀,begin_mean U X N₀,?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact (vec_bound _).trans (by
        simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) s 2) (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)))
    | succ k ih =>
      obtain ⟨M,e,b⟩ := ih (by omega)
      have h := bad M (e.long d (by omega))
      unfold Stays at h
      push Not at h
      obtain ⟨g,w,l⟩ := h
      have y := (conjugate_blend (U g) M q l).2.2
      refine ⟨_,e.advance d w,?_⟩
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((k:ℝ)*_),←add_assoc]
      exact (add_le_add y le_rfl).trans b
  obtain ⟨M,_,h⟩ := build n le_rfl
  linarith only [sq_nonneg ‖vec M‖,h,price]
end Growth.UnitMeans
end
@[expose] public noncomputable section
namespace Growth.UnitMeans
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
omit [FiniteDimensional ℝ E] in
theorem Mean.trace (e : Mean U X n N₀ M₀) : realTr M₀ = realTr N₀ := by
  apply e (fun M => realTr M = realTr N₀)
  · intro A B a b
    rw [blend,map_smul,map_add,a,b,smul_eq_mul]
    ring
  intro g _
  rw [turn,realTr_comm]
  rw [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

omit [FiniteDimensional ℝ E] in
theorem Mean.norm (e : Mean U X n N₀ M₀) (a : ‖N₀‖ ≤ 1) : ‖M₀‖ ≤ 1 :=
  e (fun M => ‖M‖ ≤ 1) (fun _ _ => blend_bound)
    (fun _ _ => (turn_norm ..).le.trans a)

theorem Mean.symm (e : Mean U X n N₀ M₀) (a : adjoint N₀ = N₀) :
    adjoint M₀ = M₀ := by
  apply e (fun M => adjoint M = M)
  · intro A B h k
    rw [blend,map_smul,map_add,h,k]
  intro g _
  rw [turn_adj,a]

omit [FiniteDimensional ℝ E] in
theorem Mean.left (e : Mean U X n N₀ M₀) (a : ∀ g ∈ X^n, ‖M₁*op (U g)*N₀‖ ≤ δ) :
    ‖M₁*M₀‖ ≤ δ := by
  apply e (fun M => ‖M₁*M‖ ≤ δ)
  · intro A B h k
    rw [blend,mul_smul_comm,mul_add]
    exact blend_bound h k
  intro g l
  rw [turn,←mul_assoc,←mul_assoc,op_right]
  exact a _ l

omit [FiniteDimensional ℝ E] in
theorem Mean.commute (e : Mean U X n N₀ M₀)
    (a : ∀ g ∈ X^n, ‖M₁*turn (U g) N₀-turn (U g) N₀*M₁‖ ≤ δ) :
    ‖M₁*M₀-M₀*M₁‖ ≤ δ := by
  apply e (fun M => ‖M₁*M-M*M₁‖ ≤ δ) _ a
  intro A B h k
  rw [blend,mul_smul_comm,smul_mul_assoc,←smul_sub,mul_add,add_mul,add_sub_add_comm]
  exact blend_bound h k

theorem plane (f : F →ₗᵢ[ℝ] E) (C : Submodule ℝ F) :
    realTr (liftOp f C.starProjection) = (finrank ℝ C:ℝ) := by
  rw [liftOp,realTr_rect,comp_assoc,Rotations.down,LinearIsometry.adjoint_comp_self]
  have y := plane_trace C.subtypeₗᵢ
  change realTr (C.subtypeL.comp (adjoint C.subtypeL)) = _ at y
  rw [Submodule.adjoint_subtypeL] at y
  exact y
end Growth.UnitMeans
end
@[expose] public noncomputable section
namespace Growth.UnitMeans
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
omit [FiniteDimensional ℝ E] in
theorem Mean.fixed (e : Mean U X n N₀ M₀)
    (a : ∀ g ∈ X^n, Stays U (turn (U g) N₀) Y δ) :
    Stays U M₀ Y δ := by
  intro y hy
  rw [commError,norm_sub_rev]
  apply e.commute
  intro g hg
  rw [norm_sub_rev]
  exact a g hg y hy

theorem dimension_bound (c : Window) :
    scale c.t 3000001 ≤ (ampl c:ℝ) := WordScales.bound c.time (by norm_num) (by norm_num)

theorem savings (c : Window) :
    scale c.t 3000001 < (((ampl c^19:ℕ):ℝ))*((loss c 6)^2/4) := by
  have p := RecordScale.pos c
  refine (dimension_bound c).trans_lt ?_
  rw [Nat.cast_pow,loss,inv_pow,←pow_mul,show 6*2=12 by decide,←mul_div_assoc,
    ←div_eq_mul_inv]
  field_simp
  have a := pow_le_pow_right₀ (RecordScale.one c) (by decide : 1 ≤ 6)
  rw [pow_one] at a
  linarith only [a,RecordScale.big c]

variable [Nontrivial E]

theorem choose (c : Window) (U : Γ →* Rot E) (d : Alphabet X)
    (s : ‖N₀‖ ≤ 1) (dim : (finrank ℝ E:ℝ) ≤ scale c.t 3000001) :
    ∃ M, Mean U X (ampl c^19) N₀ M ∧ Stays U M X (loss c 6) :=
  average U d s (loss_pos ..).le (dim.trans_lt (savings c))
end Growth.UnitMeans
end
@[expose] public noncomputable section
namespace Growth.UnitMeans
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
theorem on_lift (w : 0 ≤ ε) (a : ∀ v ∈ Cᗮ, ‖N₀ (f v)‖ ≤ ε*‖v‖) :
    ‖N₀*liftOp f Cᗮ.starProjection‖ ≤ ε := by
  apply opNorm_le_bound _ w
  intro x
  exact (a _ (Cᗮ.starProjection_apply_mem (Rotations.down f x))).trans
    (mul_le_mul_of_nonneg_left ((Cᗮ.norm_starProjection_apply_le _).trans
      (Rotations.down_le f x)) w)

theorem outside (a : MatchedUnits.Aligned U f J K C X n ε) (p : 0 ≤ ε)
    (u : g₀ ∈ X^n) : ‖leak f*op (U g₀)*liftOp f Cᗮ.starProjection‖ ≤ ε :=
  on_lift p (fun _ h => (a _ u _ h).1)

theorem moves (a : MatchedUnits.Aligned U f J K C X n ε) (p : 0 ≤ ε)
    (u : g₀ ∈ X^n) (l : Fin 4) :
    ‖MatchedUnits.bracket (member f J K l) (U g₀)*liftOp f Cᗮ.starProjection‖ ≤ ε :=
  on_lift p (fun _ h => (a _ u _ h).2 l)

theorem applied (a : MatchedUnits.Aligned U f J K C X n ε) (p : 0 ≤ ε) (d : Alphabet X)
    (q : k+1 ≤ n) (v : Mean U X k (liftOp f Cᗮ.starProjection) M₀)
    (y : g₀ ∈ X) (l : Fin 4) :
    ‖MatchedUnits.bracket (member f J K l) (U g₀)*M₀‖ ≤ 2*ε := by
  apply v.left
  intro g hg
  have w := d.pad (show g₀*g ∈ X^(k+1) by rw [pow_succ'];exact mem_mul.mpr ⟨_,y,_,hg,rfl⟩) q
  have b (N P : E →L[ℝ] E) :
      MatchedUnits.bracket N (U g₀)*op (U g)*P =
        MatchedUnits.bracket N (U (g₀*g))*P - op (U g₀)*(MatchedUnits.bracket N (U g)*P) := by
    rw [map_mul,MatchedUnits.bracket,MatchedUnits.bracket,MatchedUnits.bracket,map_mul]
    noncomm_ring
  rw [b,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (moves a p w l) ?_)
  rw [op_left]
  exact moves a p (d.pad hg (by omega)) l
end Growth.UnitMeans
end


/- Growth project. Uniform control of the common midpoint average.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MeanBounds
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
theorem central (s : ScalarList J K) (g : forbidden J K C = C) (f : F →ₗᵢ[ℝ] E)
    (l : Fin 4) :
    member f J K l * liftOp f Cᗮ.starProjection = liftOp f Cᗮ.starProjection * member f J K l := by
  have v := Front.field_project s g (N:=units4 J K l) (unit_form J K l)
  have e : Cᗮ.starProjection = 1-C.starProjection := by
    ext x
    rw [sub_apply,one_apply_eq_self]
    exact eq_sub_iff_add_eq'.mpr (C.starProjection_add_starProjection_orthogonal x)
  rw [member,←lift_mul,←lift_mul,e,mul_sub,sub_mul,mul_one,one_mul,v]

theorem error (V : Rot E) (e : adjoint N₁ = N₁)
    (s : adjoint N₀ = N₀ ∨ adjoint N₀ = -N₀)
    (y : N₀*N₁ = N₁*N₀) (p : ‖MatchedUnits.bracket N₀ V*N₁‖ ≤ ε) :
    ‖N₀*turn V N₁ - turn V N₁*N₀‖ ≤ 2*ε := by
  have g : ‖N₁*(N₀*op V⁻¹-op V⁻¹*N₀)‖ ≤ ε := by
    rw [MatchedUnits.bracket,← adjoint.norm_map,transpose_mul,e,map_sub,
      transpose_mul,transpose_mul,adj_op] at p
    rcases s with k|k
    · rw [k,←neg_sub,mul_neg,norm_neg] at p
      exact p
    rw [k,mul_neg,neg_mul,neg_sub_neg] at p
    exact p
  have h : N₀*turn V N₁ - turn V N₁*N₀ =
      MatchedUnits.bracket N₀ V*N₁*op V⁻¹ + op V*(N₁*(N₀*op V⁻¹-op V⁻¹*N₀)) := by
    rw [turn,MatchedUnits.bracket,sub_mul,sub_mul,mul_sub,mul_sub,mul_assoc (op V) N₀ N₁,y]
    noncomm_ring
  rw [h,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [op_right,op_left]
  exact add_le_add p g

theorem near (a : MatchedUnits.Aligned U f J K C X n ε) (p : 0 ≤ ε)
    (s : ScalarList J K) (g : forbidden J K C = C)
    (e : Mean U X n (liftOp f Cᗮ.starProjection) M₀) (l : Fin 4) :
    ‖member f J K l*M₀-M₀*member f J K l‖ ≤ 2*ε := by
  apply e.commute
  intro x hx
  have h := member_adj s f l
  split at h
  · exact error _ (by rw [lift_adjoint,proj_adj]) (.inl h) (central s g f l)
      (UnitMeans.moves a p hx l)
  exact error _ (by rw [lift_adjoint,proj_adj]) (.inr h) (central s g f l)
    (UnitMeans.moves a p hx l)
end Growth.MeanBounds
end
@[expose] public noncomputable section
namespace Growth.MeanBounds
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
theorem complement (a : Matched c R U ξ i r f J K h C X)
    (b : Block c R U H ξ i r f J K h) :
    Stays U (liftOp f Cᗮ.starProjection) (orbitAt c R ξ (start r h+2))
      (tolAt c i (level h+94)) := by
  have y := b.approx (start r h+2) (by omega) (by omega)
  have j := y.choose
  obtain ⟨A,d,_,_⟩ := j
  have p : ‖(1:F →L[ℝ] F)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun _ => by simp)
  have l := lift_fixed d (ep ..).le p (δ:=0) (by
    intro x _
    rw [commError,one_mul,mul_one,sub_self,norm_zero])
  have e : liftOp f Cᗮ.starProjection = liftOp f 1 - liftOp f C.starProjection := by
    ext x
    simp only [lift_apply,sub_apply,one_apply_eq_self]
    rw [←map_sub]
    exact congrArg f (eq_sub_iff_add_eq'.mpr (C.starProjection_add_starProjection_orthogonal _))
  rw [e]
  intro x hx
  have v := l x hx
  rw [zero_add] at v
  refine le_trans ?_ (plus' c i (show level h ≤ level h+93 by omega))
  rw [commError,sub_mul,mul_sub,sub_sub_sub_comm,norm_sub_rev]
  exact (norm_sub_le _ _).trans (add_le_add (a.fixed _ hx) v)

theorem orbits (a : Matched c R U ξ i r f J K h C X)
    (b : Block c R U H ξ i r f J K h) (d : Common c S D L R σ U V H ξ i r)
    (e : Mean U X (ampl c^20) (liftOp f Cᗮ.starProjection) M₀)
    (l : start r h+3 ≤ j) (w : j ≤ start r h+10) :
    Stays U M₀ (orbitAt c R ξ j) (tolAt c i (level h+95)) := by
  have m := b.stage
  have y := d.transport (k:=start r h+2) (j:=j) (by unfold start;omega)
    (by omega) (by unfold start at w;omega)
  exact e.fixed fun _ hx => TransportCuts.slide y (a.size hx) (complement a b)
end Growth.MeanBounds
end
@[expose] public noncomputable section
namespace Growth.MeanBounds
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
structure Average (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) (X : Finset Γ)
    (M : E →L[ℝ] E) : Prop where
  norm : ‖M‖ ≤ 1
  symm : adjoint M = M
  trace : (finrank ℝ F:ℝ) ≤ realTr M + thresholdRank c
  small : ‖leak f*M‖ ≤ loss c 59
  comm : ∀ l, ‖member f J K l*M-M*member f J K l‖ ≤ 2*loss c 59
  move : ∀ j, start r h+3 ≤ j → j ≤ start r h+10 →
    Stays U M (orbitAt c R ξ j) (tolAt c i (level h+95))
  fixed : Stays U M X (loss c 6)
  units : ∀ g ∈ X, ∀ l,
    ‖MatchedUnits.bracket (member f J K l) (U g)*M‖ ≤ 2*loss c 59

theorem make [Nontrivial E] (a : Matched c R U ξ i r f J K h C X)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (d : Common c S D L R σ U V H ξ i r) :
    ∃ M, Average c R U ξ i r f J K h X M := by
  have t : ampl c^19+1 ≤ ampl c^20 := by
    have y : 1 < ampl c := by
      exact_mod_cast (show (1:ℝ) < ampl c by linarith only [RecordScale.big c])
    exact pow_lt_pow_right₀ y (by decide : 19 < 20)
  have p := (lift_norm f Cᗮ.starProjection).trans Cᗮ.starProjection_norm_le
  obtain ⟨M,e,k⟩ := UnitMeans.choose c U a.words p d.input.dim
  have u := e.long a.words (by omega : ampl c^19 ≤ ampl c^20)
  have l := (loss_pos c 59).le
  refine ⟨M,e.norm p,e.symm (by rw [lift_adjoint,proj_adj]),?_,
    u.left (fun _ hx => UnitMeans.outside a.product l hx),near a.product l jk a.field u,
    fun _ => orbits a b d u,k,fun _ z => applied a.product l a.words t e z⟩
  rw [e.trace,UnitMeans.plane]
  exact_mod_cast (show finrank ℝ F ≤ finrank ℝ Cᗮ+thresholdRank c by
    have := C.finrank_add_finrank_orthogonal
    have := a.rank
    omega)
end Growth.MeanBounds
end

/- Growth project. Field averaging preserves both estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FieldMean
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
def averageUnit (J D : F →L[ℝ] F) :=
  if J = 0 then D else blend D (adjoint J * D * J)

theorem central (m : J = 0 ∨ Imaginary J) (T : F →L[ℝ] F) :
    J * averageUnit J T = averageUnit J T * J := by
  rw [averageUnit]
  split
  · next h => rw [h,mul_zero,zero_mul]
  rw [blend,mul_smul_comm,smul_mul_assoc]
  exact congrArg ((1/2:ℝ) • ·) (plusConj_comm m T)

theorem keep (m : K = 0 ∨ Imaginary K) (e : K*J = -(J*K)) (h : J*T = T*J) :
    J * averageUnit K T = averageUnit K T * J := by
  rw [averageUnit]
  split
  · exact h
  rw [blend,mul_smul_comm,smul_mul_assoc]
  exact congrArg ((1/2:ℝ) • ·) (plusConj_keeps m e h)

theorem lift_average (p : J ≠ 0) (f : F →ₗᵢ[ℝ] E) (T : F →L[ℝ] F) :
    liftOp f (averageUnit J T) =
      blend (liftOp f T) (adjoint (liftOp f J)*liftOp f T*liftOp f J) := by
  rw [averageUnit,ite_eq_right p,lift_adjoint,←lift_mul,←lift_mul,blend,blend]
  ext x
  simp only [lift_apply,smul_apply,add_apply,map_smul,map_add]

def turnMean (J K T : F →L[ℝ] F) := averageUnit K (averageUnit J T)

theorem commute (jk : ScalarList J K) (T : F →L[ℝ] F) :
    J * turnMean J K T = turnMean J K T * J ∧
      K * turnMean J K T = turnMean J K T * K := by
  obtain ⟨j,k,e⟩ := scalar_cases jk
  exact ⟨keep k e (central j T),central k _⟩

omit [FiniteDimensional ℝ E] in
theorem triple (a : ‖N₀‖ ≤ 1) (b : ‖N₁‖ ≤ δ) (c : ‖N₂‖ ≤ 1) :
    ‖N₀*N₁*N₂‖ ≤ δ :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) c).trans
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)))

omit [FiniteDimensional ℝ E] in
theorem prod_move (a : ‖N₀‖ ≤ 1) (b : ‖N₁‖ ≤ 1) (c : ‖N₂‖ ≤ 1)
    (u : Stays U N₀ X ε) (v : Stays U N₁ X ε) (w : Stays U N₂ X ε) :
    Stays U (N₀*N₁*N₂) X (3*ε) := by
  have y : ‖N₀*N₁‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  intro x hx
  exact (commError_mul (commError_mul (u _ hx) (v _ hx) a b) (w _ hx) y c).trans_eq (by ring)
end Growth.FieldMean
end
@[expose] public noncomputable section
namespace Growth.FieldMean
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
omit [FiniteDimensional ℝ E] in
theorem mix_move (u : Stays U N₀ X ε) (v : Stays U N₁ X ε) :
    Stays U (blend N₀ N₁) X ε := by
  intro x hx
  rw [commError,blend,mul_smul_comm,smul_mul_assoc,←smul_sub,mul_add,add_mul,add_sub_add_comm]
  exact blend_bound (u _ hx) (v _ hx)

omit [FiniteDimensional ℝ E] in
theorem mix_close (a : ‖N₀-M₀‖ ≤ ε) (b : ‖N₁-M₀‖ ≤ ε) :
    ‖blend N₀ N₁-M₀‖ ≤ ε := by
  have z : blend N₀ N₁-M₀ = blend (N₀-M₀) (N₁-M₀) := by
    rw [blend,blend]
    module
  rw [z]
  exact blend_bound a b

theorem mix_symm (a : adjoint N₀ = N₀) (b : adjoint N₁ = N₁) :
    adjoint (blend N₀ N₁) = blend N₀ N₁ := by
  rw [blend,map_smul,map_add,a,b]

theorem right (m : adjoint M₀ = M₀) (s : ‖leak f*M₀‖ ≤ ε) :
    ‖M₀*leak f‖ ≤ ε := by
  rw [←adjoint.norm_map,transpose_mul,m,leak,map_sub,lift_adjoint,adj_id,adj_id]
  exact s

theorem conjugate (s : ‖leak f*M₀‖ ≤ ε)
    (u : ‖N₀‖ ≤ 1) (e : adjoint N₀*N₀ = liftOp f 1)
    (w : ‖N₀*M₀-M₀*N₀‖ ≤ 2*ε) (v : ‖N₁-M₀‖ ≤ δ) :
    ‖adjoint N₀*N₁*N₀-M₀‖ ≤ δ+3*ε := by
  have p := (adjoint.norm_map _).le.trans u
  have y := triple p v u
  have b := (norm_mul_le (adjoint N₀) _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) p).trans w)
  have t : adjoint N₀*N₁*N₀-M₀ =
      (adjoint N₀*(N₁-M₀)*N₀ - adjoint N₀*(N₀*M₀-M₀*N₀)) - leak f*M₀ := by
    rw [leak,←e]
    noncomm_ring
  rw [t]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add y b)) s).trans_eq (by ring)
end Growth.FieldMean
end
@[expose] public noncomputable section
namespace Growth.FieldMean
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
structure Good (U : Γ →* Rot E) (W : Finset Γ) (M : E →L[ℝ] E)
    (N : E →L[ℝ] E) (δ ε : ℝ) : Prop where
  norm : ‖N‖ ≤ 1
  symm : adjoint N = N
  move : Stays U N W δ
  close : ‖N-M‖ ≤ ε

theorem Good.step (g : Good U X M₀ (liftOp f T) δ ε)
    (b : J = 0 ∨ Imaginary J) (d : 0 ≤ δ) (p : 0 ≤ η)
    (l : ‖leak f*M₀‖ ≤ η) (v : Stays U (liftOp f J) X δ)
    (q : ‖liftOp f J*M₀-M₀*liftOp f J‖ ≤ 2*η) :
    Good U X M₀ (liftOp f (averageUnit J T)) (3*δ) (ε+3*η) := by
  have h := QuietBrackets.Stays.up g.move (show δ ≤ 3*δ by linarith)
  have y := g.close.trans (show ε ≤ ε+3*η by linarith)
  by_cases e : J = 0
  · rw [averageUnit,ite_eq_left e]
    exact ⟨g.norm,g.symm,h,y⟩
  have u := (lift_norm f J).trans (scalar_norm b)
  have a := (adjoint.norm_map _).le.trans u
  have r : adjoint (liftOp f J)*liftOp f J = liftOp f 1 := by
    rw [lift_adjoint,←lift_mul,(b.resolve_left e).gram]
  rw [lift_average e]
  refine ⟨blend_bound g.norm (triple a g.norm u),mix_symm g.symm ?_,
    mix_move h (prod_move a g.norm u ?_ g.move v),mix_close y (conjugate l u r q g.close)⟩
  · rw [transpose_mul,transpose_mul,adjoint_adjoint,g.symm,mul_assoc]
  exact fun _ hx => (commError_adjoint _ _).le.trans (v _ hx)
end Growth.FieldMean
end
@[expose] public noncomputable section
namespace Growth.FieldMean
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
theorem start_mean (n : ‖M₀‖ ≤ 1) (r : adjoint M₀ = M₀)
    (s : Stays U M₀ X δ) (l : ‖leak f*M₀‖ ≤ η)
    (p : Stays U (liftOp f 1) X δ) :
    Good U X M₀ (liftOp f (pullOp f M₀)) (3*δ) (2*η) := by
  have u : ‖(1:F →L[ℝ] F)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun _ => by simp)
  have y := (lift_norm f 1).trans u
  rw [pull_lift]
  refine ⟨triple y n y,?_,prod_move y n y p s p,?_⟩
  · rw [transpose_mul,transpose_mul,r,lift_adjoint,adj_id,mul_assoc]
  have z : liftOp f 1*M₀*liftOp f 1-M₀ = -(liftOp f 1*(M₀*leak f)) - leak f*M₀ := by
    rw [leak]
    noncomm_ring
  rw [z,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ l)
  rw [norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) y).trans (right r l))

theorem field (b : Block c R U H ξ i r f J K h)
    (s : ScalarList J K) (m : Average c R U ξ i r f J K h D₃ M₀)
    (l : start r h+3 ≤ j) (w : j ≤ start r h+10) :
    Good U (orbitAt c R ξ j) M₀ (liftOp f (turnMean J K (pullOp f M₀)))
      (tolAt c i (level h+96)) (8*loss c 59) := by
  have g := m.move j l w
  have d := b.approx j (by omega) w
  have y (q : Fin 4) := QuietBrackets.Stays.up (member_move s d (ep ..).le q)
    (ScalarPrices.step c i (by norm_num : (2:ℝ) ≤ 10^15)
      (by omega : level h+1 ≤ level h+95))
  have a := start_mean m.norm m.symm g m.small (show Stays U (liftOp f 1) _ _ from y 0)
  obtain ⟨p,u,_⟩ := scalar_cases s
  have x := (ep c i (level h+95)).le
  have r := (loss_pos c 59).le
  have j₁ := a.step p (by positivity) r m.small
    (QuietBrackets.Stays.up (show Stays U (liftOp f J) _ _ from y 1) (by linarith only [x]))
    (m.comm 1)
  have k₁ := j₁.step u (by positivity) r m.small
    (QuietBrackets.Stays.up (show Stays U (liftOp f K) _ _ from y 2) (by linarith only [x]))
    (m.comm 2)
  refine ⟨k₁.norm,k₁.symm,QuietBrackets.Stays.up k₁.move ?_,k₁.close.trans_eq (by ring)⟩
  exact (show 3*(3*(3*tolAt c i (level h+95))) = 27*tolAt c i (level h+95) by ring).le.trans
    (ScalarPrices.step c i (by norm_num) le_rfl)
end Growth.FieldMean
end
@[expose] public noncomputable section
namespace Growth.FieldMean
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
structure Clean (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) (X : Finset Γ)
    (T : F →L[ℝ] F) : Prop where
  norm : ‖liftOp f T‖ ≤ 1
  symm : adjoint (liftOp f T) = liftOp f T
  trace : (finrank ℝ F:ℝ) ≤ realTr (liftOp f T) + thresholdRank c + 1
  comm : J*T = T*J ∧ K*T = T*K
  move : ∀ j, start r h+3 ≤ j → j ≤ start r h+10 →
    Stays U (liftOp f T) (orbitAt c R ξ j) (tolAt c i (level h+96))
  fixed : Stays U (liftOp f T) X (loss c 5)
  units : ∀ g ∈ X, ∀ l,
    ‖MatchedUnits.bracket (member f J K l) (U g)*liftOp f T‖ ≤ loss c 58

omit [FiniteDimensional ℝ E] in
theorem perturbed (M N V : E →L[ℝ] E) (b : ‖V‖ ≤ 1)
    (s : ‖M*V-V*M‖ ≤ δ) (h : ‖N-M‖ ≤ ε) : ‖N*V-V*N‖ ≤ δ+2*ε := by
  rw [show N*V-V*N = (M*V-V*M)+((N-M)*V-V*(N-M)) by noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add s ?_)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b).trans h))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) b).trans h)))

theorem clean (b : Block c R U H ξ i r f J K h)
    (s : ScalarList J K) (m : Average c R U ξ i r f J K h D₃ M₀)
    (d : (finrank ℝ E:ℝ) ≤ scale c.t 3000001) :
    ∃ T, Clean c R U ξ i r f J K h D₃ T := by
  have y := field b s m (j:=start r h+3) le_rfl (by omega)
  let T := turnMean J K (pullOp f M₀)
  let N := liftOp f T
  have p : ‖N-M₀‖ ≤ 8*loss c 59 := y.close
  have g := RecordScale.big c
  refine ⟨T,y.norm,y.symm,?_,commute s _,fun _ l w => (field b s m l w).move,?_,?_⟩
  · have q := (abs_le.mp (realTr_bound (N-M₀))).1
    rw [map_sub] at q
    have u : dR E*‖N-M₀‖ ≤ 1 := by
      have a := cost c (d.trans (dimension_bound c)) (by decide : 1+1 ≤ 59)
      have w : 8*loss c 1 ≤ 1 := by
        have z := cost c (by linarith only [g] : (8:ℝ) ≤ ampl c) (by decide : 0+1 ≤ 1)
        simpa only [loss,pow_zero,inv_one] using z
      refine (mul_le_mul_of_nonneg_left p (dR_nonneg _)).trans ?_
      unfold dR
      linarith only [a,w]
    change _ ≤ realTr N+_+_
    linarith only [m.trace,q,u]
  · intro x hx
    refine (perturbed M₀ N _ (norm_op (U x)) (m.fixed _ hx) p).trans ?_
    linarith only [loss_anti c (by decide : 6 ≤ 59),cost c
      (by linarith only [g] : (17:ℝ) ≤ ampl c) (by decide : 5+1 ≤ 6)]
  intro x hx l
  let W := MatchedUnits.bracket (member f J K l) (U x)
  have w : ‖W‖ ≤ 2 := opNorm_le_bound _ (by norm_num) (bracket_le (member_norm s f l) _)
  change ‖W*N‖ ≤ _
  rw [show W*N = W*M₀+W*(N-M₀) by rw [mul_sub];abel]
  refine (norm_add_le _ _).trans ((add_le_add (m.units _ hx l)
    ((norm_mul_le ..).trans (mul_le_mul w p (norm_nonneg _) (by norm_num)))).trans ?_)
  linarith only [cost c (by linarith only [g] : (18:ℝ) ≤ ampl c) (by decide : 58+1 ≤ 59)]
end Growth.FieldMean
end

/- Growth project. The high subspace recovers the dimension and inherits two commutator bounds.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ActiveCut
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
theorem dimensions (s : NumericalWindow.Sized c) (p : (d:ℝ) ≤ scale c.t 3000001) :
    2*(d:ℝ)^2 ≤ ampl c ∧ (d:ℝ)^3 ≤ ampl c := by
  have h := scale_pos c.t 3000001
  have a := NumericalWindow.more s.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (3000001:ℝ)+3000001+1 ≤ 6000010)
  rw [scale_add,←sq] at a
  constructor
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) p 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans
      (a.trans (WordScales.bound c.time (by norm_num) (by norm_num)))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) p 3).trans ?_
  rw [pow_succ,sq,←scale_add,←scale_add]
  exact WordScales.bound c.time (by norm_num) (by norm_num)

theorem small (s : NumericalWindow.Sized c) (p : (d:ℝ) ≤ scale c.t 3000001) :
    (d:ℝ)*Real.sqrt ((d:ℝ)*loss c 1) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (loss_pos ..).le),one_pow,
    ←mul_assoc,←pow_succ,loss,pow_one,←div_eq_mul_inv]
  exact (div_le_one (RecordScale.pos c)).mpr (dimensions s p).2

theorem part (M : E →L[ℝ] E) (W : Submodule ℝ E) (n : ‖M‖ ≤ 1) :
    realTr (M*W.starProjection) ≤ finrank ℝ W := by
  have e : realTr (M*W.starProjection) = realTr (pullOp W.subtypeₗᵢ M) := by
    change realTr ((M.comp W.subtypeL).comp W.orthogonalProjectionOnto) = _
    rw [realTr_rect,←Submodule.adjoint_subtypeL]
    rfl
  rw [e]
  exact (le_abs_self _).trans ((realTr_bound _).trans
    (mul_le_of_le_one_right (dR_nonneg _) ((pull_norm _ _).trans n)))

theorem trace (s : NumericalWindow.Sized c) (p : (finrank ℝ E:ℝ) ≤ scale c.t 3000001)
    (q : HighCut (adjoint M₀*M₀) W M₁ (loss c 1)) (n : ‖M₀‖ ≤ 1) :
    realTr M₀ ≤ (finrank ℝ W:ℝ)+1 := by
  have a : M₀ = M₀*W.starProjection+M₀*Wᗮ.starProjection := by
    ext x
    rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,←map_add,starProjection_add_starProjection_orthogonal]
  calc
    _ = realTr (M₀*W.starProjection+M₀*Wᗮ.starProjection) := congrArg realTr a
    _ ≤ _ := by
      rw [map_add]
      exact add_le_add (part _ _ n) ((le_abs_self _).trans ((realTr_bound _).trans
        ((mul_le_mul_of_nonneg_left q.tiny (dR_nonneg _)).trans (small s p))))
end Growth.ActiveCut
end
@[expose] public noncomputable section
namespace Growth.ActiveCut
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
theorem comm (q : HighCut (adjoint M₀*M₀) W M₁ (loss c 1))
    (s : NumericalWindow.Sized c) (p : (finrank ℝ E:ℝ) ≤ scale c.t 3000001)
    (n : ‖M₀‖ ≤ 1) (v : Stays U M₀ X δ) :
    Stays U W.starProjection X ((ampl c:ℝ)^2*δ) := by
  intro x hx
  have e := v x hx
  have a := (adjoint.norm_map _).le.trans n
  have b : ‖(adjoint M₀*M₀)*op (U x)-op (U x)*(adjoint M₀*M₀)‖ ≤ 2*δ :=
    (commError_mul ((commError_adjoint _ _).le.trans e) e a n).trans_eq (by ring)
  have u := RecordScale.pos c
  have t : 0 ≤ δ := (norm_nonneg _).trans e
  refine (q.proj _).trans ?_
  rw [loss,pow_one,inv_inv]
  calc
    _ ≤ (finrank ℝ E:ℝ)^2*((ampl c:ℝ)*(2*δ)) := by gcongr
    _ = (2*(finrank ℝ E:ℝ)^2)*((ampl c:ℝ)*δ) := by ring
    _ ≤ (ampl c:ℝ)^2*δ := (mul_le_mul_of_nonneg_right (dimensions s p).1
      (by positivity)).trans_eq (by ring)

theorem close (b : Clean c R U ξ i r f J K h X T)
    (q : HighCut (adjoint (liftOp f T)*liftOp f T) W M₁ (loss c 1))
    (s : NumericalWindow.Sized c) (p : (finrank ℝ E:ℝ) ≤ scale c.t 3000001) :
    Stays U W.starProjection X (loss c 3) ∧
    ∀ j, start r h+3 ≤ j → j ≤ start r h+10 →
    Stays U W.starProjection (orbitAt c R ξ j) (tolAt c i (level h+98)) := by
  constructor
  · have y := comm q s p b.norm b.fixed
    rwa [show (ampl c:ℝ)^2*loss c 5 = loss c 3 from RecordScale.shift c 3 2] at y
  intro j l w
  have g : (ampl c:ℝ) ≤ c.B := by
    rw [s.medium]
    exact Nat.cast_le.mpr (WordScales.order c.time (by norm_num))
  apply QuietBrackets.Stays.up (comm q s p b.norm (b.move j l w))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) g 2)
    (ep c i _).le).trans_eq (ScalarPrices.advance c i (level h+96) 2)

theorem on_units (b : Clean c R U ξ i r f J K h X T)
    (q : HighCut (adjoint (liftOp f T)*liftOp f T) W M₁ (loss c 1)) (x) (hx : x ∈ X) (l) :
    ‖MatchedUnits.bracket (member f J K l) (U x)*W.starProjection‖ ≤ loss c 56 := by
  have e := active_projection q b.norm (δ:=loss c 58) (A:=MatchedUnits.bracket (member f J K l) (U x))
    (by rw [b.symm];exact b.units _ hx l)
  refine e.trans_eq ?_
  rw [loss,loss,loss,pow_one,inv_inv]
  have p := RecordScale.pos c
  field_simp
end Growth.ActiveCut
end
@[expose] public noncomputable section
namespace Growth.ActiveCut
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
theorem image (b : Clean c R U ξ i r f J K h X T)
    (q : HighCut (adjoint (liftOp f T)*liftOp f T) W M₁ (loss c 1)) :
    ∃ P : Submodule ℝ F, P.map f.toLinearMap = W := by
  have e : leak f * liftOp f T = 0 := by
    rw [leak,sub_mul,←lift_mul,one_mul,one_mul,sub_self]
  have y := active_projection q b.norm (δ:=0) (A:=leak f)
    (by rw [b.symm,e,norm_zero])
  rw [zero_mul,zero_mul] at y
  have t := norm_le_zero_iff.mp y
  refine ⟨W.comap f.toLinearMap,le_antisymm (Submodule.map_comap_le ..) ?_⟩
  intro x hx
  have a : leak f (W.starProjection x) = 0 := DFunLike.congr_fun t x
  rw [starProjection_eq_self_iff.mpr hx,leak,sub_apply,one_apply_eq_self,
    lift_apply,one_apply_eq_self,sub_eq_zero] at a
  exact ⟨Rotations.down f x,show f (Rotations.down f x) ∈ W from a ▸ hx,a.symm⟩

theorem inject (f : F →ₗᵢ[ℝ] E) (h : liftOp f J = liftOp f K) : J = K := by
  ext x
  apply f.injective
  rw [←lift_on f J,←lift_on f K,h]

theorem exact_comm (b : Clean c R U ξ i r f J K h X T)
    (q : HighCut (adjoint (liftOp f T)*liftOp f T) W M₁ (loss c 1))
    (g : P.map f.toLinearMap = W) (v : M*T = T*M) :
    P.starProjection*M = M*P.starProjection := by
  have y : liftOp f M*liftOp f T = liftOp f T*liftOp f M := by rw [←lift_mul,v,lift_mul]
  apply inject f
  rw [lift_mul,lift_mul,lift_projection,congrArg (fun Z : Submodule ℝ E => Z.starProjection) g]
  apply q.compatible
  rw [b.symm,mul_assoc,←y,←mul_assoc,←y,mul_assoc]
end Growth.ActiveCut
end
@[expose] public noncomputable section
namespace Growth.ActiveCut
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
structure Active (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) (X : Finset Γ)
    (P : Submodule ℝ F) : Prop where
  dim : finrank ℝ F ≤ finrank ℝ P + thresholdRank c + 2
  left : P.starProjection*J = J*P.starProjection
  right : P.starProjection*K = K*P.starProjection
  move : ∀ j, start r h+3 ≤ j → j ≤ start r h+10 →
    Stays U (liftOp f P.starProjection) (orbitAt c R ξ j) (tolAt c i (level h+98))
  fixed : Stays U (liftOp f P.starProjection) X (loss c 3)
  units : ∀ g ∈ X, ∀ l,
    ‖MatchedUnits.bracket (member f J K l) (U g)*liftOp f P.starProjection‖ ≤ loss c 56

theorem active (s : NumericalWindow.Sized c) (p : (finrank ℝ E:ℝ) ≤ scale c.t 3000001)
    (b : Clean c R U ξ i r f J K h X T) : ∃ P, Active c R U ξ i r f J K h X P := by
  obtain ⟨W,N,e⟩ := gram_cut (liftOp f T) (loss_pos c 1)
    (by rw [loss,pow_one];exact inv_le_one_of_one_le₀ (RecordScale.one _))
  obtain ⟨P,y⟩ := image b e
  have yp := congrArg (fun Z : Submodule ℝ E => Z.starProjection) y
  have q := trace s p e b.norm
  rw [←y,map_rank] at q
  obtain ⟨x,z⟩ := close b e s p
  refine ⟨P,?_,exact_comm b e y b.comm.1,exact_comm b e y b.comm.2,?_,?_,?_⟩
  · have v : (finrank ℝ F:ℝ) ≤ (finrank ℝ P:ℝ) + (thresholdRank c:ℝ) + 2 := by
      linarith only [b.trace,q]
    exact_mod_cast v
  · rw [lift_projection,yp]
    exact z
  · rw [lift_projection,yp]
    exact x
  rw [lift_projection,yp]
  exact on_units b e
end Growth.ActiveCut
end

/- Growth project. Orthogonal correction on the surviving space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CorrectedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
theorem restrict (jk : ScalarList J K) (a : P.starProjection*J = J*P.starProjection)
    (b : P.starProjection*K = K*P.starProjection) :
    ScalarList (compress P J) (compress P K) := by
  have z : compress P (0 : F →L[ℝ] F) = 0 := by
    ext v
    rw [coe_compress]
    simp
  rcases jk with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,t⟩
  · exact .inl ⟨z,z⟩
  · exact .inr (.inl ⟨j.restrict a,z⟩)
  exact .inr (.inr ⟨j.restrict a,k.restrict b,compress_anti a t⟩)

theorem midway (j : J = 0 ∨ Imaginary J) (n : ‖T‖ ≤ 1) (e : ‖J*T-T*J‖ ≤ ε) :
    ‖averageUnit J T‖ ≤ 1 ∧ ‖T - averageUnit J T‖ ≤ ε := by
  by_cases p : J = 0
  · rw [averageUnit,ite_eq_left p,sub_self,norm_zero]
    exact ⟨n,(norm_nonneg _).trans e⟩
  have a := j.resolve_left p
  have t : averageUnit J T = evenPart J T := by
    rw [averageUnit,ite_eq_right p,blend,evenPart,a.skew,neg_mul,neg_mul,one_div]
  rw [t]
  exact ⟨a.even_bound n,a.even_close e⟩

theorem contract (jk : ScalarList J K) (n : ‖T‖ ≤ 1)
    (u : ‖J*T-T*J‖ ≤ ε) (v : ‖K*T-T*K‖ ≤ ε) :
    ‖turnMean J K T‖ ≤ 1 ∧ ‖T-turnMean J K T‖ ≤ 4*ε := by
  obtain ⟨j,k,_⟩ := scalar_cases jk
  obtain ⟨m,h⟩ := midway j n u
  have a : ‖K‖ ≤ 1 := by
    rcases k with rfl|b
    · simp
    exact b.norm
  have b := perturbed T (averageUnit J T) K a (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev] : ‖averageUnit J T-T‖ ≤ ε) (δ:=ε)
  rw [norm_sub_rev] at b
  obtain ⟨l,w⟩ := midway k m b
  exact ⟨l,((norm_sub_le_norm_sub_add_norm_sub _ (averageUnit J T) _).trans
    (add_le_add h w)).trans_eq (by ring)⟩
end Growth.CorrectedUnits
end
@[expose] public noncomputable section
namespace Growth.CorrectedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
omit [FiniteDimensional ℝ E] in
theorem adjust (jk : ScalarList J K) (p : 0 ≤ ε) (m : 5*ε ≤ 1/2)
    (n : ‖T‖ ≤ 1) (t : ∀ v, ‖O (f v)-f (T v)‖ ≤ ε*‖v‖)
    (u : ‖J*T-T*J‖ ≤ ε) (v : ‖K*T-T*K‖ ≤ ε) :
    ∃ Z : Rot F, Track f O Z (10*ε) ∧ MatchingAlphabet.Linear J K Z := by
  obtain ⟨l,w⟩ := contract jk n u v
  have e (x) : ‖O (f x)-f (turnMean J K T x)‖ ≤ 5*ε*‖x‖ := by
    rw [← sub_add_sub_cancel _ (f (T x)),show 5*ε = ε+4*ε by ring,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (t x) ?_)
    rw [← map_sub,f.norm_map]
    exact ((T-turnMean J K T).le_opNorm x).trans (mul_le_mul_of_nonneg_right w (norm_nonneg _))
  have low (x) : (1-5*ε)*‖x‖ ≤ ‖turnMean J K T x‖ := by
    have b := (norm_sub_norm_le _ _).trans (e x)
    rw [O.norm_map,f.norm_map,f.norm_map] at b
    linarith only [b]
  obtain ⟨Z,d,a⟩ := central_polar _ (by positivity) m l low
  have sk (L : F →L[ℝ] F) (h : L = 0 ∨ Imaginary L) : adjoint L = -L := by
    rcases h with rfl|y
    · simp
    exact y.skew
  obtain ⟨j,k,_⟩ := scalar_cases jk
  obtain ⟨s,t'⟩ := FieldMean.commute jk T
  refine ⟨Z,?_,(a J (sk _ j) s.symm).symm,(a K (sk _ k) t'.symm).symm⟩
  intro x
  rw [← sub_add_sub_cancel _ (f (turnMean J K T x)),show 10*ε = 5*ε+5*ε by ring,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (e x) ?_)
  rw [← map_sub,f.norm_map,norm_sub_rev]
  exact ((op Z-turnMean J K T).le_opNorm x).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))
end Growth.CorrectedUnits
end
@[expose] public noncomputable section
namespace Growth.CorrectedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
theorem nearby (d : commError (liftOp f P.starProjection) O ≤ ε) (v : P) :
    ‖O ((f.comp P.subtypeₗᵢ) v) -
      (f.comp P.subtypeₗᵢ) (compress P (pullOp f (op O)) v)‖ ≤ ε*‖v‖ := by
  have w := ((liftOp f P.starProjection*op O-op O*liftOp f P.starProjection).le_opNorm
    (f v)).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,lift_on,
    starProjection_eq_self_iff.mpr v.property,f.norm_map,norm_sub_rev,lift_apply] at w
  exact w

theorem linear (p : 0 ≤ ε) (a : P.starProjection*J = J*P.starProjection)
    (u : ‖MatchedUnits.bracket (liftOp f J) O*liftOp f P.starProjection‖ ≤ ε) :
    ‖compress P J * compress P (pullOp f (op O)) -
      compress P (pullOp f (op O)) * compress P J‖ ≤ ε := by
  rw [compress_left a,compress_right a,←compress_sub]
  apply opNorm_le_bound _ p
  intro v
  let A := MatchedUnits.bracket (liftOp f J) O*liftOp f P.starProjection
  have w := (A.le_opNorm (f v)).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  rw [f.norm_map] at w
  have y : (J*pullOp f (op O)-pullOp f (op O)*J) v = Rotations.down f (A (f v)) := by
    dsimp only [A,MatchedUnits.bracket]
    rw [mul_apply_eq_comp,lift_on,starProjection_eq_self_iff.mpr v.property,
      sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,lift_on,lift_apply,map_sub,down_on]
    rfl
  rw [←Submodule.norm_coe,coe_compress,y]
  exact (P.norm_starProjection_apply_le _).trans ((Rotations.down_le _ _).trans w)

theorem correction (jk : ScalarList J K) (p : 0 ≤ ε) (m : 5*ε ≤ 1/2)
    (a : P.starProjection*J = J*P.starProjection) (b : P.starProjection*K = K*P.starProjection)
    (d : Stays U (liftOp f P.starProjection) X ε)
    (q : ∀ g ∈ X, ∀ l, ‖MatchedUnits.bracket (member f J K l) (U g)*liftOp f P.starProjection‖ ≤ ε)
    (w : 10*ε ≤ δ) :
    Approx U (f.comp P.subtypeₗᵢ) X (compress P J) (compress P K) δ := by
  intro g h
  obtain ⟨Z,t,l⟩ := adjust (CorrectedUnits.restrict jk a b) p m
    ((compress_le P _).trans ((pull_norm f _).trans (norm_op _))) (nearby (d _ h))
    (linear p a (q _ h 1)) (linear p b (q _ h 2))
  exact ⟨Z,t.relax w,l⟩
end Growth.CorrectedUnits
end
@[expose] public noncomputable section
namespace Growth.CorrectedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
theorem differences (jk : ScalarList J K) (t : Active c R U ξ i r f J K h X P) :
    Approx U (f.comp P.subtypeₗᵢ) X (compress P J) (compress P K) (loss c 2) := by
  have b := cost c (by linarith only [RecordScale.big c] : (10:ℝ) ≤ ampl c) (le_refl (2+1))
  have w : loss c 2 ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (RecordScale.one _))
  exact correction jk (loss_pos ..).le (by linarith only [b,w]) t.left t.right t.fixed
    (fun g h l => (t.units g h l).trans (loss_anti _ (by decide))) b

theorem letters (jk : ScalarList J K) (t : Active c R U ξ i r f J K h X P)
    (b : Block c R U H ξ i r f J K h) (l : start r h+3 ≤ j) (w : j ≤ start r h+10) :
    Approx U (f.comp P.subtypeₗᵢ) (orbitAt c R ξ j) (compress P J) (compress P K)
      (tolAt c i (level h+99)) := by
  have u := tiny c i (a:=level h+98) (by have := b.stage;unfold level;omega)
  refine correction jk (ep ..).le (by linarith only [u]) t.left t.right (t.move j l w) ?_
    (step _ _ (by norm_num) le_rfl)
  intro x hx m
  have y := member_move jk (b.approx j (by omega) w) (ep ..).le m x hx
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((lift_norm ..).trans P.starProjection_norm_le)).trans
    (y.trans (step _ _ (by norm_num) (by omega))))
end Growth.CorrectedUnits
end

/- Growth project. Scalar estimates and rigidity on the common space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CommonActions
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
open CorrectedUnits
theorem compose (f : F →ₗᵢ[ℝ] E) (g : Q →ₗᵢ[ℝ] F) (Y : Q →L[ℝ] Q) :
    liftOp (f.comp g) Y = liftOp f (liftOp g Y) := by
  have e : inc (f.comp g) = (inc f).comp (inc g) := rfl
  rw [liftOp,Rotations.down,e,adjoint_comp]
  rfl

theorem restrict_error (b : RankError T r ε) (P : Submodule ℝ F) :
    RankError (compress P T) r ε := by
  obtain ⟨W,Y,d,m,s⟩ := b
  refine ⟨W.map P.orthogonalProjectionOnto.toLinearMap,compress P Y,
    (Submodule.finrank_map_le ..).trans d,?_,?_⟩
  · intro x
    exact ⟨Y x,m _,rfl⟩
  rw [←compress_sub]
  exact (compress_le ..).trans s

theorem unlift (P : Submodule ℝ F) (T : P →L[ℝ] P) :
    compress P (liftOp P.subtypeₗᵢ T) = T := by
  ext v
  rw [coe_compress]
  have e : liftOp P.subtypeₗᵢ T v = ↑(T v) := lift_on P.subtypeₗᵢ T v
  rw [e,starProjection_eq_self_iff.mpr (T v).property]

theorem restrict_fits (a : P.starProjection*J = J*P.starProjection)
    {Y : P →L[ℝ] P} (s : Fits (liftOp P.subtypeₗᵢ Y) J K r ε) :
    Fits Y (compress P J) (compress P K) r ε := by
  obtain ⟨u,v,w,x,e⟩ := s
  refine ⟨u,v,w,x,?_⟩
  have b := restrict_error e P
  rw [compress_sub,unlift] at b
  have y : compress P (u • (1:F →L[ℝ] F)+v • J+w • K+x • (J*K)) =
      u • (1:P →L[ℝ] P)+v • compress P J+w • compress P K+x • (compress P J*compress P K) := by
    rw [compress_left a,←compress_one P]
    ext t
    simp only [smul_apply,add_apply,Submodule.coe_smul_of_tower,Submodule.coe_add,coe_compress,map_smul,map_add]
  rwa [y] at b
end Growth.CommonActions
end
@[expose] public noncomputable section
namespace Growth.CommonActions
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
open CorrectedUnits
def Strict (B : Finset (Rot F)) (J K : F →L[ℝ] F) (c : Window) (i h : ℕ) :=
  Rotations.Rigid B op (thresholdRank c) (tolAt c i (level h+160)) ∧
    ∀ T : F →L[ℝ] F, ‖T‖ ≤ 1 → Fixed B id T (tolAt c i (level h+160)) →
      Fits T J K (thresholdRank c) (err c 20)

theorem strict (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h) (t : Active c R U ξ i r f J K h X P)
    (l : start r h+3 ≤ j) (w : j ≤ start r h+10) :
    ∃ B : Finset (Rot P),
      Correspond U (f.comp P.subtypeₗᵢ) (orbitAt c R ξ j) B
        (compress P J) (compress P K) (tolAt c i (level h+99)) ∧
      Strict B (compress P J) (compress P K) c i h := by
  have m := b.stage
  have y := plus' c i (by omega : level h+99 ≤ level h+160)
  have g := a.at_letter (k:=j) (by unfold start at l;omega) (by unfold start at w;omega)
  obtain ⟨B,p⟩ := (CorrectedUnits.letters jk t b l w).letter g.1.alpha (ep ..).le
  refine ⟨B,p,?_,?_⟩
  · have u := y.trans (monotone c i (by unfold level;omega : level h+160+1 ≤ 100000000))
    have sub : ∀ x, (f.comp P.subtypeₗᵢ) x ∈ H := fun x => b.sub x
    intro C v
    have d := g.2.1 _ (TrackedBlocks.sub (P:=C) sub) (fun z hz => by
      rw [←lift_projection]
      exact (from_fixed p C.starProjection_norm_le v z hz).trans u)
    rw [map_rank] at d
    rcases d with p|p
    · exact .inl (Nat.lt_ceil.mpr p)
    right
    apply Nat.lt_ceil.mpr
    have e : (finrank ℝ C:ℝ)+(finrank ℝ Cᗮ:ℝ) ≤ finrank ℝ H := by
      exact_mod_cast (C.finrank_add_finrank_orthogonal.le.trans (TrackedBlocks.size sub))
    linarith only [p,e]
  intro T d v
  refine restrict_fits t.left (sc j (by omega) w _ ((lift_norm ..).trans d) ?_)
  rw [←compose]
  exact QuietBrackets.Stays.up (from_fixed p d v) (y.trans (monotone _ _ (by omega)))
end Growth.CommonActions
end
@[expose] public noncomputable section
namespace Growth.CommonActions
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
open CorrectedUnits
structure Arena (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) : Prop where
  stage : h ≤ 2
  sub : ∀ x, f x ∈ H
  high : (finrank ℝ F:ℝ) ≤ scale c.t 3000001
  low : scale c.t 2999999 ≤ (finrank ℝ F:ℝ)
  gap : finrank ℝ H ≤ finrank ℝ F + 5*thresholdRank c
  units : ScalarList J K
  alph : ∀ j, start r h+3 ≤ j → j ≤ start r h+10 →
    ∃ B, Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (level h+99)) ∧ Strict B J K c i h

theorem arena (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h) (t : Active c R U ξ i r f J K h X P) :
    Arena c R U H ξ i r (f.comp P.subtypeₗᵢ) (compress P J) (compress P K) h := by
  have m := Nat.mul_le_mul_right (thresholdRank c) b.stage
  have v := b.dim
  have u := t.dim
  have y := rank_pos c
  refine ⟨b.stage,fun x => b.sub x,(Nat.cast_le.mpr (Submodule.finrank_le P)).trans (b.size a),
    ?_,by omega,CorrectedUnits.restrict jk t.left t.right,fun _ => strict a b jk sc t⟩
  have p : (finrank ℝ F:ℝ) ≤ 2*(finrank ℝ P:ℝ) := by
    have := (dims s a b).1
    exact_mod_cast (by omega : finrank ℝ F ≤ 2*finrank ℝ P)
  linarith only [p,(dims s a b).2]
end Growth.CommonActions
end
@[expose] public noncomputable section
namespace Growth.CommonActions
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
open CorrectedUnits
theorem family (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (price : ∀ x y, (ρ₀ x)⁻¹*ρ₀ y ∈ R^(c.z^20)) (d : D₀.Nonempty) :
    ∃ D₁ ⊆ D₀, D₁.Nonempty ∧ D₀.card ≤ D₁.card*casesAt c ∧
      ∃ (h : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F),
        Arena c R U H ξ i r f J K h ∧ Approx U f (pairs ρ₀ D₁) J K (loss c 2) := by
  have p : 0 < (finrank ℝ H:ℝ) := lt_trans (by have := scale_pos c.t 2999999;positivity) a.height
  have : Nontrivial E := finrank_pos_iff.mp ((Nat.cast_pos.mp p).trans_le (Submodule.finrank_le H))
  obtain ⟨h,F,_,_,_,f,J,K,b,jk,sc⟩ := select_field s a
  obtain ⟨D₁,e,m,g,C,n⟩ := MatchedUnits.select s a b jk sc price d
  obtain ⟨M,y⟩ := MeanBounds.make n b jk a
  obtain ⟨T,hT⟩ := clean b jk y a.input.dim
  obtain ⟨P,z⟩ := active s a.input.dim hT
  exact ⟨D₁,e,m,g,h,P,_,_,_,_,_,_,arena s a b jk sc z,CorrectedUnits.differences jk z⟩

theorem fraction (s : NumericalWindow.Sized c) (d : D₀.card ≤ D₁.card*casesAt c)
    (ne : D₀.Nonempty) :
    (D₀.card:ℝ) ≤ Real.exp (scale c.t 3500000)*D₁.card := by
  have p : 0 < casesAt c := Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le d)
  have q := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr p)).mp
    ((RecordScale.record s).trans (scale_mono (NumericalWindow.positive c.time).le
      (by norm_num : (1010000:ℝ) ≤ 3500000)))
  rw [mul_comm] at d
  exact (show (D₀.card:ℝ) ≤ (casesAt c:ℝ)*D₁.card by exact_mod_cast d).trans
    (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _))

theorem slack (c : Window) : loss c 2 ≤ JoinedAlphabet.slack c.t := by
  refine (loss_anti c (by decide : 1 ≤ 2)).trans ?_
  rw [loss,pow_one]
  exact WordScales.antitone c.time (by norm_num : (999490:ℝ) ≤ 999500)
end Growth.CommonActions
end
@[expose] public noncomputable section
namespace Growth.CommonActions
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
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
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
open MatchedUnits
variable {C : Submodule ℝ F} {M₀ M₁ : E →L[ℝ] E}
open UnitMeans
variable {M₂ : E →L[ℝ] E}
open MeanBounds
variable {T₁ T₂ : F →L[ℝ] F}
open FieldMean
variable {W₁ W₂ : Submodule ℝ E}
open ActiveCut
open CorrectedUnits
theorem labels (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    {Y : Finset G} (sub : Y ⊆ S^(c.z^10)) (ne : Y.Nonempty) :
    ∃ (h : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F),
      Arena c R U H ξ i r f J K h ∧ Differences Y σ U f R J K (c.z^20) c.t := by
  have h (x : G) : ∃ g ∈ R^(c.z^10), x ∈ Y → σ g = x := by
    by_cases p : x ∈ Y
    · have m := sub p
      rw [←a.input.image,←image_pow] at m
      obtain ⟨g,w,e⟩ := mem_image.mp m
      exact ⟨g,w,fun _ => e⟩
    exact ⟨1,one_mem_pow a.input.first.unit,fun u => (p u).elim⟩
  choose ρ p q using h
  have price (x y : G) : (ρ x)⁻¹*ρ y ∈ R^(c.z^20) := by
    apply a.input.first.pad (BGT.Walks.mem_power ((a.input.first.power _).inv _ (p x)) (p y))
    have v := (c.add (by have := c.top;omega : 2 ≤ c.z) (j:=10)).trans (c.up (by decide : 11 ≤ 20))
    rwa [←two_mul]
  obtain ⟨Z,e,m,g,h,F,_,_,_,f,J,K,b,w⟩ := family s a price ne
  obtain ⟨x,hx⟩ := m
  refine ⟨h,F,_,_,_,f,J,K,b,⟨Z,e,⟨x,hx⟩,fraction s g ne,σ (ρ x)⁻¹,?_⟩⟩
  intro y hy
  obtain ⟨T,t,l⟩ := w _ (pair_mem.mpr ⟨x,hx,y,hy,rfl⟩)
  exact ⟨_,price x y,by rw [map_mul,q _ (e hy)],T,l,t.relax (slack _)⟩
end Growth.CommonActions
end
