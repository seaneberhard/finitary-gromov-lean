/- Growth project. The length available for the short law and for detection.
   Apache-2.0. -/
module
public import PowerGap.BeyondFields
public import PowerGap.LawCost
public import PowerGap.BeyondCoordinates
public import PowerGap.ProductAction

@[expose] public noncomputable section
namespace Growth.LawLength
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
def lengthAt (c : Window) (i h : ℕ) := horizon c i / c.B^(level h+110)

theorem fee (c : Window) (i h) : lengthAt c i h*c.B^(level h+110) ≤ horizon c i :=
  Nat.div_mul_le_self _ _

theorem large (c : Window) (i) (p : h ≤ 2) : c.z^2 ≤ lengthAt c i h := by
  apply (Nat.le_div_iff_mul_le (pow_pos c.bp _)).mpr
  rw [mul_comm]
  exact (c.add (c.tower (by unfold level;omega))).trans
    ((c.up (by decide)).trans ((lower c i).trans (medium ..)))

theorem window_fee (c : Window) (i h) : lengthAt c i h*c.B^4 ≤ window c i := by
  apply le_of_mul_le_mul_right _ c.bp
  rw [mul_assoc,←pow_succ,mul_comm (window c i)]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.bp (by omega : 4+1 ≤ level h+110))).trans
    (fee c i h)

theorem inside (c : Window) (i h) : lengthAt c i h ≤ c.z^51 :=
  (Nat.div_le_self _ _).trans (upper ..)

theorem pay (c : Window) (i h) :
    lengthAt c i h * tolAt c i (level h+110) ≤ 1 := by
  rw [tolAt,←mul_div_assoc,div_le_one (Nat.cast_pos.mpr (hp ..))]
  exact_mod_cast fee c i h

theorem close (c : Window) (i h) (p : a+1 ≤ level h+110) :
    lengthAt c i h * tolAt c i a ≤ (c.B:ℝ)⁻¹ := by
  rw [←one_div,le_div_iff₀ (ScalarPrices.bp c),mul_assoc,mul_comm (tolAt ..),ScalarPrices.next]
  exact (mul_le_mul_of_nonneg_left (monotone _ _ p) (Nat.cast_nonneg _)).trans (pay ..)

theorem agree (s : NumericalWindow.Sized c) (i h) :
    lengthAt c i h * tolAt c i (level h+99) ≤ JoinedAlphabet.slack c.t := by
  refine (close c i h (by omega)).trans ?_
  rw [s.medium]
  exact WordScales.antitone c.time (by norm_num : (999490:ℝ) ≤ 999600)
end Growth.LawLength
end
@[expose] public noncomputable section
namespace Growth.LawLength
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
theorem price (c : Window) (i h) :
    ((c.B*lengthAt c i h*cap c.t:ℕ):ℝ)*tolAt c i (level h+101) ≤ MatrixDetection.tol/4 := by
  have b := ScalarPrices.bp c
  have v : (c.B:ℝ)⁻¹ ≤ MatrixDetection.tol/4 := by
    rw [←one_div,div_le_iff₀ b,MatrixDetection.tol]
    linarith only [base c]
  have e : c.B*lengthAt c i h*cap c.t ≤ lengthAt c i h*c.B^2 := by
    rw [sq,←mul_assoc,mul_comm (lengthAt ..)]
    exact Nat.mul_le_mul_left _ c.cap
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (ep ..).le).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,ScalarPrices.advance]
  exact (close c i h (by omega)).trans v

theorem widths (c : Window) (i) (p : h ≤ 2) :
    c.m^2 ≤ lengthAt c i h ∧
    2*(c.B*lengthAt c i h*cap c.t)+2*(c.B*c.m^2) ≤ window c i := by
  have l := (Nat.pow_le_pow_left c.middle 2).trans (large c i p)
  refine ⟨l,?_⟩
  have e : c.B*lengthAt c i h*cap c.t ≤ lengthAt c i h*c.B^2 := by
    rw [sq,←mul_assoc,mul_comm (lengthAt ..)]
    exact Nat.mul_le_mul_left _ c.cap
  have v : c.B*c.m^2 ≤ lengthAt c i h*c.B^2 := by
    rw [mul_comm c.B]
    exact Nat.mul_le_mul l (Nat.le_self_pow (by decide) _)
  have w : lengthAt c i h*c.B^2*4 ≤ window c i := by
    have t : 4 ≤ c.B^2 := (show 4 ≤ c.B by have := c.big;omega).trans (Nat.le_self_pow (by decide) _)
    apply le_trans (Nat.mul_le_mul_left _ t)
    rw [mul_assoc,←pow_add]
    exact window_fee c i h
  omega

theorem cut_fee (c : Window) (i) (p : h ≤ 2) :
    2*(2*(tolAt c i (level h+99)+tolAt c i (level h+160))) ≤ OrbitWindow.cut c ∧
    c.B*tolAt c i (level h+101) ≤ OrbitWindow.cut c := by
  have t := (brief c i (a:=level h+161) (by unfold level;omega)).trans
    (show ((c.z:ℝ)^40)⁻¹ ≤ OrbitWindow.cut c from
      inv_anti₀ (pow_pos c.pos _) (c.mono (by decide)))
  constructor
  · have x := step c i (by norm_num : (8:ℝ) ≤ 10^15) (le_refl (level h+160+1))
    have y := monotone c i (by omega : level h+99 ≤ level h+160)
    linarith only [x,y,t]
  rw [ScalarPrices.next]
  exact (monotone c i (by omega : level h+101+1 ≤ level h+161)).trans t
end Growth.LawLength
end
@[expose] public noncomputable section
namespace Growth.LawLength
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
theorem slots (c : Window) :
    c.z^20*cap c.t ≤ c.z^40 ∧ c.z^20*cap c.t+2*ShortNormalTests.moves c.t ≤ c.z^60 := by
  have e : c.z^20*cap c.t ≤ c.z^40 := by
    rw [mul_comm]
    exact (c.add (c.cap.trans c.base)).trans (c.up (by decide))
  have y := c.active.trans (c.pads (by decide : 0 < 40))
  have v := (c.add (by have := c.top;omega : 3 ≤ c.z) (j:=40)).trans (c.up (by decide : 41 ≤ 60))
  exact ⟨e,by omega⟩

theorem costs (s : NumericalWindow.Sized c) (i) (p : h ≤ 2) (a : c.z^60 ≤ j) :
    Costs (c.z^20) j (lengthAt c i h) (window c i) c.B c.m (c.z^170) (c.z^220)
      (tolAt c i (level h+99)) (tolAt c i (level h+101)) (tolAt c i (level h+160)) c.t := by
  have m := c.bp.trans_le c.lower
  have f := c.fast c.middle m
  have v := cut_fee c i p
  refine ⟨?_,c.up (by decide),(widths c i p).2,(widths c i p).1,
    (pow_pos c.zp _).trans_le (large c i p),(slots c).2.trans a,price c i h,
    (ep ..).le,agree s i h,?_,v.1.trans f,v.2.trans f⟩
  · rw [mul_comm]
    exact (c.add (c.cap.trans c.base)).trans (c.up (by decide))
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^12)
    (by linarith only [base c,(Nat.cast_le.mpr c.lower : (c.B:ℝ) ≤ c.m)])
end Growth.LawLength
end


/- Growth project. Detection and separated rotations on the common space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LocalTests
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
open LawLength QuietSupply
open BGT.Gap.Power.Rotations.Front.Moving
variable {Y₄ : Finset G} {μ : Law F}
def sectionOf (f : F →ₗᵢ[ℝ] E) := LinearMap.range f.toLinearMap
def rest (f : F →ₗᵢ[ℝ] E) (H : Submodule ℝ E) := (sectionOf f)ᗮ ⊓ H

omit [FiniteDimensional ℝ F] in
theorem covers (f : F →ₗᵢ[ℝ] E) : Projects f (sectionOf f).starProjection := by
  refine ⟨(sectionOf f).starProjection_norm_le,fun x => ?_⟩
  exact (sectionOf f).starProjection_apply_mem x

theorem sections (s : NumericalWindow.Sized c) (b : Arena c R U H ξ i r f J K h) :
    (finrank ℝ (rest f H):ℝ) ≤ scale c.t 2999900 ∧
    (sectionOf f).starProjection+(rest f H).starProjection = H.starProjection := by
  have sub : sectionOf f ≤ H := by
    rintro _ ⟨y,rfl⟩
    exact b.sub _
  refine ⟨?_,together sub⟩
  have d : finrank ℝ (sectionOf f) = finrank ℝ F := by
    rw [sectionOf,←Submodule.map_top,map_rank,finrank_top]
  have e : finrank ℝ (sectionOf f)+finrank ℝ (rest f H) = finrank ℝ H :=
    Submodule.finrank_add_inf_finrank_orthogonal sub
  have p := b.gap
  have q : (finrank ℝ (rest f H):ℝ) ≤ 5*(thresholdRank c:ℝ) :=
    by exact_mod_cast (by omega : finrank ℝ (rest f H) ≤ 5*thresholdRank c)
  have y := NumericalWindow.more s.high (by norm_num : (10:ℝ) ≤ 10^90)
    (by norm_num : (2999800:ℝ)+1 ≤ 2999900)
  linarith only [q,rank_limit c,y]

theorem stays (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Arena c R U H ξ i r f J K h) (l : start r h+3 ≤ j) (u : j ≤ start r h+10) :
    ∀ y ∈ orbitAt c R ξ j, commError (sectionOf f).starProjection (U y) ≤ tolAt c i (level h+101) ∧
      commError (rest f H).starProjection (U y) ≤ tolAt c i (level h+101) := by
  have m := b.stage
  obtain ⟨B,t,_⟩ := b.alph j l u
  have tr : Approx U f (orbitAt c R ξ j) J K (tolAt c i (level h+99)) := by
    intro x hx
    obtain ⟨V,y,z⟩ := t.left _ hx
    exact ⟨V,z,t.linear _ y⟩
  have d := (a.at_letter (k:=j) (by unfold start at l;omega) (by unfold start at u;omega)).2.2.1
  rw [ScalarPrices.first] at d
  have p := tr.range t.pos
  have y := minus (sections s b).2 p d
  intro x hx
  exact ⟨(p x hx).trans (step _ _ (by norm_num) (by omega)),(y x hx).trans
    ((plus c i (by omega : 1 ≤ level h+99)).trans (monotone _ _ (by omega)))⟩
end Growth.LocalTests
end
@[expose] public noncomputable section
namespace Growth.LocalTests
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
open LawLength QuietSupply
open BGT.Gap.Power.Rotations.Front.Moving
variable {Y₄ : Finset G} {μ : Law F}
theorem size (l : Alphabet R) (d : LocalSet c R σ X) (i h) :
    X^(lengthAt c i h) ⊆ R^(c.z^170) := by
  have e : X^(lengthAt c i h) ⊆ (R^(c.z^100))^(lengthAt c i h) := pow_subset_pow_left d.size
  rw [←pow_mul] at e
  have w : c.z^100*lengthAt c i h ≤ c.z^170 := by
    apply le_trans (Nat.mul_le_mul_left _ (LawLength.inside c i h))
    rw [←pow_add]
    exact c.up (by decide)
  exact e.trans (pow_subset_pow_right l.unit w)

theorem supply (a : Ground c S D L R σ U V) (d : LocalSet c R σ X) (i) (p : h ≤ 2) :
    scale c.t 3999999 ≤ Real.log (((X.image σ)^lengthAt c i h).card) := by
  have u : 1 ∈ X.image σ := by simpa using mem_image_of_mem σ d.alpha.unit
  have q := (c.pads (by decide : 0 < 2)).trans (LawLength.large c i p)
  exact (a.supply _ d).trans (Real.log_le_log
    (Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow u⟩))
    (Nat.cast_le.mpr (card_le_card (pow_subset_pow_right u q))))

theorem site (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Arena c R U H ξ i r f J K h) (l : start r h+4 ≤ j) (u : j ≤ start r h+10) :
    Site U σ R (orbitAt c R ξ (start r h+3)) (ξ j) S (sectionOf f).starProjection (rest f H)
      L D (c.z^220) (c.z^170) (c.z^20) (spanAt c j) (lengthAt c i h) (window c i) c.B c.m
      (tolAt c i (level h+99)) (tolAt c i (level h+101)) (tolAt c i (level h+160)) c.t := by
  have m := b.stage
  have lo : r ≤ start r h+3 := by unfold start;omega
  have hi : j ≤ r+32 := by unfold start at u;omega
  have g := a.input
  have d := (a.at_letter (k:=j) (by omega) hi).1
  have w := a.endAt.bound hi
  have p := a.endAt.list.seed _ w
  have v := a.endAt.list.live _ w
  have e := a.at_letter lo (by omega)
  refine ⟨LawLength.costs s i m (SuccessiveOrbits.room w).1,g.marking,g.reserve,
    pow_pos c.zp _,g.first,g.image,e.1.alpha,g.first.pad p (c.pads (by decide)),v,
    (sections s b).1,?_,stays s a b le_rfl (by omega),?_,g.test _ (g.short v p),g.agree,?_,
    supply g d i m⟩
  · intro x hx
    exact a.transport lo (by omega : start r h+3 < j) hi _ (g.first.pad hx (slots c).1)
  · rw [(sections s b).2]
    exact e.2.2.2
  exact size g.first d i h
end Growth.LocalTests
end
@[expose] public noncomputable section
namespace Growth.LocalTests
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
open CommonActions TestingOrbit
open JoinedAlphabet hiding tiny
variable {q : ℕ}
open LawLength QuietSupply
open BGT.Gap.Power.Rotations.Front.Moving
variable {Y₄ : Finset G} {μ : Law F}
theorem spread (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Arena c R U H ξ i r f J K h) (l : start r h+3 ≤ j) (u : j ≤ start r h+10)
    (t : Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (level h+99))) :
    Spread c B (tolAt c i (level h+160)) := by
  have m := b.stage
  have lo : r ≤ j := by unfold start at l;omega
  have hi : j ≤ r+32 := by unfold start at u;omega
  have e := a.at_letter lo hi
  have y := cut_fee c i m
  have x := sections s b
  refine QuietSupply.spread (a.supply j lo hi) e.1.alpha (W:=rest f H) (k:=window c i)
    (by rw [x.2];exact e.2.2.2) ?_ (covers f) x.1 ?_ t ?_ y.1
  · rw [←two_mul]
    exact (c.add (by have := c.top;omega)).trans ((c.up (by decide)).trans (lower ..))
  · intro z hz
    have v : (1:ℝ) ≤ c.B := unit c
    exact (stays s a b l u z hz).2.trans
      ((le_mul_of_one_le_left (ep ..).le v).trans y.2)
  rw [Nat.cast_pow]
  have p := c.pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (brief c i (by unfold FieldWindow.level;omega)) (by positivity : 0 ≤ (c.z:ℝ)^2))
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact c.mono (by decide)

theorem excludes (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Arena c R U H ξ i r f J K h)
    (v : Differences Y₄ σ U f R J K (c.z^20) c.t) (res : ResistantSet.Resistant Y₄ c.t)
    (l : start r h+4 ≤ j) (u : j ≤ start r h+10)
    (t : Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (level h+99)))
    (d : Record B P J K μ (lengthAt c i h) c.t)
    (fix : Fixed B id P.starProjection (tolAt c i (level h+160))) : False := by
  have : Nontrivial F := finrank_pos_iff.mp (Nat.cast_pos.mp ((scale_pos ..).trans_le b.low))
  exact TestingOrbit.excludes (site s a b l u) (covers f) res t v d fix
end Growth.LocalTests
end

/- Growth project. Short laws in a layer of the expected dimension.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LayerCosts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
structure Layer (c : Window) (d : ℕ) : Prop where
  sized : Sized c
  low : scale c.t 2999999 ≤ (d:ℝ)
  high : (d:ℝ) ≤ scale c.t 3000001

theorem Layer.big (p : Layer c d) : (10:ℝ)^90 ≤ d :=
  (NumericalWindow.large p.sized.high (by norm_num)).trans p.low
theorem Layer.dp (p : Layer c d) : (0:ℝ) < d := by linarith only [p.big]
theorem Layer.pos (p : Layer c d) : 0 < d := Nat.cast_pos.mp p.dp
theorem Layer.one (p : Layer c d) : (1:ℝ) ≤ d := by linarith only [p.big]
theorem Layer.high_log (p : Layer c d) : log d ≤ 3000001*c.t :=
  (Real.log_le_iff_le_exp p.dp).mpr p.high

theorem Layer.wide (p : Layer c d) :
    (thresholdRank c:ℝ)*scale c.t 110 ≤ (d:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (rank_limit c) (scale_pos ..).le).trans ?_
  rw [mul_assoc,←scale_add]
  exact (NumericalWindow.more p.sized.high (by norm_num) (by norm_num)).trans p.low

theorem Layer.room (p : Layer c d) :
    (10:ℝ)^90*(thresholdRank c:ℝ) ≤ d := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (NumericalWindow.large p.sized.high (by norm_num))
    (Nat.cast_nonneg _)).trans p.wide

theorem Layer.margin (p : Layer c d) (u : k ≤ 1000000000000) : k*thresholdRank c ≤ d := by
  have v : (k:ℝ) ≤ 1000000000000 := by exact_mod_cast u
  exact_mod_cast (mul_le_mul_of_nonneg_right (v.trans
    (by norm_num : (1000000000000:ℝ) ≤ 10^90)) (Nat.cast_nonneg _)).trans p.room

theorem Layer.poly (p : Layer c d) (u : k ≤ 300) : (d:ℝ)^k ≤ c.B := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) p.high k).trans ?_
  rw [scale,←Real.exp_nat_mul,←mul_assoc,p.sized.medium]
  have v : (k:ℝ) ≤ 300 := by exact_mod_cast u
  exact WordScales.bound c.time (by norm_num) (by linarith only [v])

theorem Layer.large (p : Layer c d) : d^10 ≤ c.B := by exact_mod_cast p.poly (by decide : 10 ≤ 300)
end Growth.LayerCosts
end
@[expose] public noncomputable section
namespace Growth.LayerCosts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
def span (c : Window) (i a : ℕ) := horizon c i / c.B^a

theorem thick (c : Window) (i) (p : a ≤ 100000000) : c.z^2 ≤ span c i a := by
  apply (Nat.le_div_iff_mul_le (pow_pos c.bp _)).mpr
  rw [mul_comm]
  exact (c.add (c.tower (by omega))).trans
    ((c.up (by decide)).trans ((lower c i).trans (medium ..)))

theorem pay (c : Window) (i a) :
    span c i a * tolAt c i a ≤ 1 := by
  rw [tolAt,←mul_div_assoc,div_le_one (Nat.cast_pos.mpr (hp ..))]
  exact_mod_cast (Nat.div_mul_le_self (horizon c i) (c.B^a))

theorem fee (c : Window) (i a b) :
    span c i (a+b)*tolAt c i a ≤ err c b := by
  rw [err,←one_div,le_div_iff₀ (pow_pos (bp c) _),mul_assoc,mul_comm (tolAt ..),advance]
  exact pay ..

theorem Layer.box (p : Layer c d) (i) (u : a ≤ 100000000) :
    2+tolAt c i a ≤ 2^d*tolAt c i a := by
  have y := p.sized.log_z.2
  have y₁ := (NumericalWindow.more p.sized.high (by norm_num : (10:ℝ) ≤ 10^90)
    (by norm_num : (1000000:ℝ)+1 ≤ 2999999)).trans p.low
  have y₂ := NumericalWindow.large p.sized.high (by norm_num : (1:ℝ) ≤ 1000000)
  have y₃ := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) d)
  have b : 4*(c.z:ℝ)^51 ≤ 2^d := by
    have := c.pos
    rw [←log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [y,y₁,y₂,y₃,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have z : 4*(horizon c i:ℝ) ≤ 2^d := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) b
    exact_mod_cast upper c i
  have l := tiny c i u
  apply le_trans (show 2+tolAt c i a ≤ 4 by linarith only [l])
  rw [tolAt,←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (hp c i))]
  exact z.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (unit c)))
end Growth.LayerCosts
end
@[expose] public noncomputable section
namespace Growth.LayerCosts
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
theorem Layer.price (p : Layer c d) : 2*(d*d^2+1) ≤ c.B := by
  have v : 4 ≤ d := by
    have x : (4:ℝ) ≤ d := by linarith only [p.big]
    exact_mod_cast x
  have m : 4*d^3 ≤ c.B := by
    apply le_trans (Nat.mul_le_mul_right _ v)
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right p.pos (by decide : 3+1 ≤ 10)).trans p.large
  rw [←pow_succ',show (2:ℕ)+1=3 by decide]
  have t := Nat.le_self_pow (by decide : 3 ≠ 0) d
  omega

theorem Layer.length (p : Layer c d) (e : j*tolAt c i (a+1) ≤ 2) :
    j*(d*d^2+1) ≤ span c i a := by
  apply (Nat.le_div_iff_mul_le (pow_pos c.bp _)).mpr
  have h : (2:ℝ)*(d*d^2+1:ℝ) ≤ c.B := by exact_mod_cast p.price
  rw [←ScalarPrices.next,mul_left_comm] at e
  have b := (mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ d*d^2+1)).trans h
  rw [mul_assoc] at b
  have y := le_of_mul_le_mul_left (b.trans_eq (mul_one _).symm) (bp c)
  rw [mul_right_comm, tolAt,←mul_div_assoc,div_le_one (Nat.cast_pos.mpr (hp ..))] at y
  exact_mod_cast y

theorem Layer.make (p : Layer c (finrank ℝ E)) (S : Finset (Rot E)) (i) (u : a+1 ≤ 100000000) :
    ∃ μ : Law E, μ.Short S (span c i a) ∧
      μ.Compares S (tolAt c i (a+1)) (tolAt c i (a+1)) (tolAt c i (a+1)) := by
  let ε := tolAt c i (a+1)
  have q : 0 < ε := ep ..
  have t : ε ≤ 1 := (tiny c i u).trans (by norm_num)
  let j := ⌈ε⁻¹⌉₊
  have v : 1 ≤ (j:ℝ)*ε := by rw [←div_le_iff₀ q,one_div];exact Nat.le_ceil _
  have w : (j:ℝ)*ε ≤ 2 :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_pos.mpr q).le).le q.le).trans
      (by rw [add_mul,one_mul,inv_mul_cancel₀ q.ne'];linarith only [t])
  obtain ⟨μ,f,g⟩ := short_law (a:=0) S q q (p.box i u) v (by simpa using p.length w)
  rw [pow_zero,inv_one,mul_one] at g
  exact ⟨μ,f,g⟩
end Growth.LayerCosts
end

/- Growth project. Record count on a polynomial mesh.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MeshCount
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
def rounds (c : Window) := ⌈50000000*c.t⌉₊

theorem slope (s : Sized c) :
    50000000*c.t ≤ (rounds c:ℝ) ∧ (rounds c:ℝ) ≤ scale c.t 2 ∧
    130000000*c.t ≤ scale c.t 2 := by
  have p := NumericalWindow.positive c.time
  have g := NumericalWindow.more s.high (by norm_num : (130000000:ℝ) ≤ 10^90)
    (by norm_num : (1:ℝ)+1 ≤ 2)
  have x : c.t ≤ scale c.t 1 := by
    unfold scale
    rw [one_mul]
    linarith only [Real.add_one_le_exp c.t]
  exact ⟨Nat.le_ceil _,by
    unfold rounds
    linarith only [g,x,c.time,Nat.ceil_lt_add_one (by positivity : 0 ≤ 50000000*c.t)],
    by linarith only [g,x]⟩

theorem log_high (p : Layer c d) : log d ≤ scale c.t 2 :=
  p.high_log.trans (by linarith only [(slope p.sized).2.2,c.time])

theorem expand (p : Layer c d) (u : (k:ℝ) ≤ scale c.t 999598) :
    (d:ℝ)^k ≤ c.B := by
  rw [p.sized.medium]
  apply le_trans _ (WordScales.lo ..)
  rw [←Real.log_le_iff_le_exp (pow_pos p.dp _),Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (log_high p) (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right u (scale_pos ..).le).trans_eq
      (by rw [←scale_add,show (999598:ℝ)+2=999600 by norm_num]))

theorem repeats (p : Layer c d) :
    (d:ℝ) ≤ 4^rounds c * ((d:ℝ)^2)⁻¹ ^2 := by
  have z : (d:ℝ)^5 ≤ 4^rounds c := by
    rw [←log_le_log_iff (pow_pos p.dp _) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat,
      show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) (rounds c))
    linarith only [h,p.high_log,(slope p.sized).1,c.time]
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by have := p.dp;positivity),←pow_mul,←pow_succ']
  exact z

theorem small_rounds (p : Layer c d) : (rounds c:ℝ) ≤ d :=
  (slope p.sized).2.1.trans ((scale_mono (NumericalWindow.positive c.time).le
    (by norm_num)).trans p.low)
end Growth.MeshCount
end
@[expose] public noncomputable section
namespace Growth.MeshCount
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
theorem mesh (p : Layer c d) : log ((2*d^40+1:ℕ):ℝ) ≤ scale c.t 2 := by
  have a : (3:ℝ) ≤ d := by linarith only [p.big]
  have x := mul_le_mul_of_nonneg_left a (pow_pos p.dp 40).le
  have e : 2*(d:ℝ)^40+1 ≤ (d:ℝ)^41 := by
    rw [pow_succ]
    linarith only [x,one_le_pow₀ p.one (n:=40)]
  push_cast
  refine (log_le_log (by positivity) e).trans ?_
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith only [p.high_log,c.time,(slope p.sized).2.2]

omit [DecidableEq I] in
theorem count (p : Layer c d)
    (n : Fintype.card D = d) (g : ((Fintype.card I:ℝ)*Fintype.card M) ≤ scale c.t 999992) :
    log ((RecordedRows.count (I × M) D (d^40) ^ rounds c:ℕ):ℝ) ≤ scale c.t 3999997 := by
  rw [RecordedRows.count,Fintype.card_prod,n,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,
    Nat.cast_mul,Nat.cast_mul]
  have a := (slope p.sized).2.1
  have b := p.high
  calc
    _ ≤ scale c.t 2*(scale c.t 999992*scale c.t 3000001 * scale c.t 2) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mesh p)
        (by positivity)) (Nat.cast_nonneg _)).trans ?_
      have x := scale_pos c.t 2
      have y := scale_pos c.t 999992
      gcongr
    _ = _ := by
      rw [←scale_add,←scale_add,←scale_add]
      norm_num

omit [DecidableEq I] in
theorem strict_count (p : Layer c d)
    (n : Fintype.card D = d) (g : (Fintype.card I:ℝ)*Fintype.card M ≤ scale c.t 999992)
    (q : scale c.t 3999999 ≤ log m) :
    RecordedRows.count (I × M) D (d^40) ^ rounds c < m := by
  have b : (0:ℝ) < m := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),Real.log_zero] at q
    exact (scale_pos ..).not_ge q
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [←Real.log_lt_log_iff _ b]
  · have e := NumericalWindow.more p.sized.high (by norm_num : (2:ℝ) ≤ 10^90)
      (by norm_num : (3999997:ℝ)+1 ≤ 3999999)
    linarith only [count p n g,q,e,scale_pos c.t 3999997]
  unfold RecordedRows.count
  positivity
end Growth.MeshCount
end
@[expose] public noncomputable section
namespace Growth.MeshCount
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
structure Size (c : Window) (d : ℕ) (I M : Type) [Fintype I] [Fintype M] : Prop where
  layer : Layer c d
  dim : (Fintype.card M:ℝ) ≤ d
  deg : (Fintype.card I:ℝ) ≤ scale c.t 450010
  area : (Fintype.card I:ℝ)*Fintype.card M ≤ scale c.t 999992

omit [DecidableEq I] in
theorem Size.order (p : Size c d I M) : (Fintype.card I:ℝ) ≤ d :=
  p.deg.trans ((scale_mono (NumericalWindow.positive c.time).le (by norm_num)).trans p.layer.low)

omit [DecidableEq I] in
theorem Size.sum (p : Size c d I M) (e : Fintype.card D = d) :
    (Fintype.card (M ⊕ D):ℝ) ≤ (d:ℝ)^2 := by
  rw [Fintype.card_sum,Nat.cast_add,e,sq]
  have y : (2:ℝ) ≤ d := by linarith only [p.layer.big]
  linarith only [p.dim,mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α:=ℝ) d)]

theorem Size.power (p : Size c d I M) (e : Fintype.card D = d) :
    (Fintype.card (I → M ⊕ D):ℝ)*Fintype.card (I → D) ≤ c.B := by
  rw [Fintype.card_fun,Fintype.card_fun,Nat.cast_pow,Nat.cast_pow,e,←mul_pow]
  have t := (mul_le_mul_of_nonneg_right (p.sum e) (Nat.cast_nonneg _)).trans_eq (pow_succ _ _).symm
  apply le_trans (pow_le_pow_left₀ (by positivity) t _)
  rw [←pow_mul]
  apply expand p.layer
  rw [Nat.cast_mul,show (2:ℕ)+1=3 by decide,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left p.deg (by norm_num : (0:ℝ) ≤ 3)).trans
    (NumericalWindow.more p.layer.sized.high (by norm_num) (by norm_num))
end Growth.MeshCount
end
@[expose] public noncomputable section
namespace Growth.MeshCount
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
theorem Size.loss (p : Size c d I M) (e : Fintype.card D = d) :
    PaddedRows.loss I (M ⊕ D) D (err c 2) ((d:ℝ)^12)⁻¹ 2 ≤
      1/(8*(d:ℝ))*(((d:ℝ)^2)⁻¹)^2 := by
  have q := p.layer
  have b := q.dp
  have y := bp c
  have t : (c.B:ℝ)*(err c 2)^2 ≤ ((d:ℝ)^22)⁻¹ := by
    refine le_trans ?_ (inv_anti₀ (pow_pos b _) (q.poly (by decide : 22 ≤ 300)))
    have z : (1:ℝ) ≤ c.B := unit _
    rw [err,inv_pow]
    field_simp
    exact one_le_pow₀ z
  have x : (Fintype.card (I → M ⊕ D):ℝ)*((err c 2)^2*Fintype.card (I → D)) ≤ ((d:ℝ)^22)⁻¹ := by
    rw [mul_comm ((err c 2)^2),←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (p.power e) (sq_nonneg _)).trans t
  have w : 2*(Fintype.card I:ℝ)*((d:ℝ)^12)⁻¹ ≤ 2*(d:ℝ)*((d:ℝ)^12)⁻¹ := by
    have := p.order
    gcongr
  unfold PaddedRows.loss
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add x
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w _) (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 2))
  have e₁ : 272 ≤ (d:ℝ)^17 := (show (272:ℝ) ≤ d by linarith only [q.big]).trans
    (le_self_pow₀ q.one (by decide))
  field_simp
  linarith only [e₁]
end Growth.MeshCount
end
@[expose] public noncomputable section
namespace Growth.MeshCount
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
theorem old (p : Layer c d) : err c 4+2*err c 4 ≤ ((d:ℝ)^16)⁻¹*(d:ℝ)⁻¹ := by
  have a : 3 ≤ (c.B:ℝ) := by linarith only [base c]
  have v : 3*(d:ℝ)^17 ≤ (c.B:ℝ)^4 :=
    (mul_le_mul a (p.poly (by decide : 17 ≤ 300)) (pow_pos p.dp _).le (bp c).le).trans
      (by rw [←sq];exact pow_le_pow_right₀ (unit c) (by decide))
  rw [←mul_inv,←pow_succ,show (16:ℕ)+1=17 by decide,←one_div,
    show err c 4+2*err c 4 = 3*err c 4 by ring,err,←div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (bp _) _) (pow_pos p.dp _),one_mul]
  exact v

theorem Size.budget (p : Size c d I M) (e : Fintype.card D = d) :
    RecordedRows.Budget I M D (d^40) (err c 4) (err c 4) (d:ℝ)⁻¹
      ((d:ℝ)^16)⁻¹ ((d:ℝ)^12)⁻¹ (err c 2) 2 (1/(8*(d:ℝ))) ((d:ℝ)^2)⁻¹ := by
  have b := p.layer.dp
  have h := p.layer.one
  refine ⟨pow_pos p.layer.pos _,by positivity,?_,old p.layer,?_,?_,by positivity,?_,
    by positivity,by positivity,p.loss e⟩
  · rw [e,Nat.cast_pow]
    field_simp
    exact one_le_pow₀ h
  · rw [e]
    field_simp
    exact one_le_pow₀ h
  · apply le_trans (mul_le_mul_of_nonneg_right (p.sum e) (by positivity))
    field_simp
    exact one_le_pow₀ h
  apply le_trans (mul_le_mul_of_nonneg_right p.order (by positivity))
  field_simp
  exact (show (2:ℝ) ≤ d by linarith only [p.layer.big]).trans (le_self_pow₀ h (by decide))
end Growth.MeshCount
end

/- Growth project. Separated rotations rule out a successful sample.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MeshTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open MeshCount (rounds)
open QuietSupply CommonActions FieldWindow
variable {S₁ : Finset (Rot E)}
def limit (c : Window) (d : ℕ) := scale c.t 100 / (d:ℝ)
def mass : ℝ := 1/10^6

theorem scarce (p : Layer c d) :
    (thresholdRank c:ℝ)*scale c.t 100 ≤ (d:ℝ)/8 := by
  have x := NumericalWindow.more p.sized.high (by norm_num : (8:ℝ) ≤ 10^90)
    (by norm_num : (100:ℝ)+1 ≤ 110)
  linarith only [p.wide,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (thresholdRank c))]

theorem spectral (p : Layer c d) :
    (d:ℝ)*(1/(4*(d:ℝ))+d*(1/(8*(d:ℝ)^2)))+thresholdRank c *limit c d < 1 ∧
    16*(2*(thresholdRank c:ℝ)+2*mass/(1/(4*(d:ℝ))-1/(8*(d:ℝ)))) ≤ d := by
  have t := p.dp
  have b : (100:ℝ)*(thresholdRank c:ℝ) ≤ d := by
    exact_mod_cast p.margin (by decide : 100 ≤ 1000000000000)
  constructor
  · rw [limit]
    field_simp
    linarith only [scarce p,t]
  have y : 1/(4*(d:ℝ))-1/(8*(d:ℝ)) = 1/(8*(d:ℝ)) := by field_simp;ring
  rw [y,mass]
  field_simp
  linarith only [b,t]

theorem sharp (p : Layer c d) :
    (64:ℝ)*(d:ℝ)^4 ≤ c.B := by
  have q : (64:ℝ) ≤ d := by linarith only [p.big]
  exact (mul_le_mul_of_nonneg_right q (pow_pos p.dp 4).le).trans
    (by rw [←pow_succ'];exact p.poly (by decide))

theorem ceiling (p : Layer c d) (v : 0 ≤ ε) (e : ε ≤ 1) :
    (d:ℝ)^2*((1/(8*(d:ℝ)^2))⁻¹ * ShortTurns.fee ε ε) ≤ c.B*ε := by
  have h : ShortTurns.fee ε ε ≤ 8*ε := by unfold ShortTurns.fee;nlinarith only [v,e]
  calc
    _ ≤ (d:ℝ)^2*((1/(8*(d:ℝ)^2))⁻¹ * (8*ε)) := by gcongr
    _ = 64*(d:ℝ)^4*ε := by rw [one_div,inv_inv];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sharp p) v
end Growth.MeshTests
end
@[expose] public noncomputable section
namespace Growth.MeshTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open MeshCount (rounds)
open QuietSupply CommonActions FieldWindow
variable {S₁ : Finset (Rot E)}
theorem separation (p : Layer c d) :
    (rounds c:ℝ)*(err c 4+((d:ℝ)^2)⁻¹)+2*((d:ℝ)^2)⁻¹ ≤ 1/20000 := by
  have h := p.dp
  have e : err c 4 ≤ ((d:ℝ)^2)⁻¹ := by
    apply le_trans (anti c (by decide : 1 ≤ 4))
    rw [err,pow_one]
    exact inv_anti₀ (by positivity) (p.poly (by decide))
  have y : (rounds c:ℝ)*(err c 4+((d:ℝ)^2)⁻¹) ≤ (d:ℝ)*(((d:ℝ)^2)⁻¹+((d:ℝ)^2)⁻¹) :=
    mul_le_mul (MeshCount.small_rounds p) (add_le_add_left e _)
      (add_nonneg (rp ..).le (by positivity)) h.le
  refine (add_le_add_left y _).trans ?_
  have b : (100000:ℝ) ≤ d := by linarith only [p.big]
  field_simp
  nlinarith only [b]

theorem hush (c : Window) :
    2*((c.z:ℝ)^20)⁻¹+2*((c.z:ℝ)^20)⁻¹ ≤ err c 4 := by
  have k : (4:ℝ) ≤ c.z := by linarith only [c.cast]
  have y := mul_le_mul k (pow_le_pow_left₀ (bp c).le (Nat.cast_le.mpr c.base) 4)
    (pow_pos (bp c) _).le c.pos.le
  have t : 4*(c.B:ℝ)^4 ≤ (c.z:ℝ)^20 := by
    rw [←pow_succ'] at y
    exact y.trans (c.mono (by decide))
  rw [show 2*((c.z:ℝ)^20)⁻¹+2*((c.z:ℝ)^20)⁻¹ = 4*((c.z:ℝ)^20)⁻¹ by ring,err,
    ←div_eq_mul_inv,←one_div,div_le_div_iff₀ (pow_pos c.pos _) (pow_pos (bp c) _),one_mul]
  exact t

theorem rank (p : Layer c (finrank ℝ E))
    (st : Strict S J K c i h) (e : finrank ℝ W ≤ thresholdRank c)
    (f : Fixed S id W.starProjection (tolAt c i (FieldWindow.level h+160))) :
    (finrank ℝ W:ℝ) ≤ scale c.t 2999800 := by
  have m := p.margin (by decide : 5 ≤ 1000000000000)
  have d : finrank ℝ W < thresholdRank c :=
    (st.1 W f).resolve_right (by have := W.finrank_add_finrank_orthogonal;omega)
  exact (Nat.lt_ceil.mp d).le
end Growth.MeshTests
end
@[expose] public noncomputable section
namespace Growth.MeshTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open MeshCount (rounds)
open QuietSupply CommonActions FieldWindow
variable {S₁ : Finset (Rot E)}
theorem supply (p : Layer c (finrank ℝ E)) (st : Strict S J K c i h) (age : h ≤ 2)
    (lots : Spread c S (tolAt c i (FieldWindow.level h+160))) :
    ∃ s : Finset (Rot E), scale c.t 3999999 ≤ log s.card ∧
      ∃ law : Law E, SampleWords.Supply S law s (thresholdRank c) (c.z^2)
        (LayerCosts.span c i (FieldWindow.level h+148)) (rounds c) (tolAt c i (FieldWindow.level h+160))
        (err c 4) (((finrank ℝ E:ℝ)^2)⁻¹) := by
  obtain ⟨s,t,x,d,q⟩ := lots
  obtain ⟨law,v,b⟩ := p.make S i (by unfold FieldWindow.level;omega : FieldWindow.level h+148+1 ≤ 100000000)
  have y := (ep c i (FieldWindow.level h+148+1)).le
  have m : tolAt c i (FieldWindow.level h+148+1) ≤ 1 :=
    (tiny c i (by unfold FieldWindow.level;omega)).trans (by norm_num)
  have z := p.dp
  refine ⟨s,x,law,t,v,⟨_,_,1/(8*(finrank ℝ E:ℝ)^2),b,y,y,by positivity,?_,?_⟩,st.1,?_,
    ⟨_,by positivity,MeshCount.repeats p,fun U a V e g => (separation p).trans_lt (d U a V e g)⟩⟩
  · field_simp
    exact p.one
  · refine (ceiling p y m).trans ?_
    rw [ScalarPrices.next]
    exact monotone _ _ (by omega)
  intro W e f U a V g
  have l := q W (rank p st e f) f
  rw [show op U-op V = (op U-1)-(op V-1) by abel,sub_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (l U a) (l V g)).trans (hush c))

theorem price (c : Window) (i) (age : h ≤ 2) :
    2*(((c.z^2:ℕ):ℝ)+LayerCosts.span c i (FieldWindow.level h+148))*tolAt c i (FieldWindow.level h+140) ≤ err c 2 := by
  have q : ((c.z^2:ℕ):ℝ) ≤ LayerCosts.span c i (FieldWindow.level h+148) :=
    Nat.cast_le.mpr (thick c i (by unfold FieldWindow.level;omega))
  have t : 4*err c 8 ≤ err c 2 := by
    rw [err,err,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (pow_pos (bp c) _) (pow_pos (bp c) _),
      one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (4:ℝ) ≤ c.B by linarith only [base c]) (pow_pos (bp _) _).le)
    rw [←pow_succ']
    exact pow_le_pow_right₀ (unit _) (by decide)
  have v : (LayerCosts.span c i (FieldWindow.level h+148):ℝ)*tolAt c i (FieldWindow.level h+140) ≤ err c 8 :=
    LayerCosts.fee c i (FieldWindow.level h+140) 8
  linarith only [v,t,mul_le_mul_of_nonneg_right q (ep c i (FieldWindow.level h+140)).le]
end Growth.MeshTests
end
@[expose] public noncomputable section
namespace Growth.MeshTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D] [DecidableEq I]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open MeshCount (rounds)
open QuietSupply CommonActions FieldWindow
variable {S₁ : Finset (Rot E)}
theorem test (u : MeshCount.Size c (finrank ℝ E) I M) (n : Fintype.card D = finrank ℝ E)
    (st : Strict S J K c i h) (age : h ≤ 2)
    (lots : Spread c S (tolAt c i (FieldWindow.level h+160))) (z : 0 ≤ x) (w : x ≤ limit c (finrank ℝ E)) :
    SampleExit.Test I M D S (thresholdRank c)
      (tolAt c i (FieldWindow.level h+140)) (tolAt c i (FieldWindow.level h+140)) x mass 2 (finrank ℝ E:ℝ)⁻¹ := by
  have p := u.layer
  have y := (ep c i (FieldWindow.level h+140)).le
  obtain ⟨s,k,law,sup⟩ := supply p st age lots
  let d := finrank ℝ E
  have b : (0:ℝ) < d := p.dp
  refine ⟨law,s,c.z^2,LayerCosts.span c i (FieldWindow.level h+148),rounds c,d^40,_,_,_,_,_,_,_,_,1/(8*(d:ℝ)^2),
    1/(4*(d:ℝ)),sup,u.budget n,MeshCount.strict_count p n u.area k,y,monotone _ _ (by omega),
    y,?_,price _ _ age,by positivity,?_,?_,z,?_,(spectral p).2⟩
  · exact (LayerCosts.fee c i (FieldWindow.level h+140) 8).trans (anti _ (by decide))
  · change 1/(8*(d:ℝ)) < 1/(4*(d:ℝ))
    field_simp
    norm_num
  · rw [abs_of_nonneg y,one_div,inv_inv]
    have g : (d:ℝ)^2*(8*(d:ℝ)^2*2) ≤ c.B :=
      (by nlinarith only [sharp p,show 0 ≤ (d:ℝ)^4 by positivity] :
        (d:ℝ)^2*(8*(d:ℝ)^2*2) ≤ c.B)
    rw [←mul_assoc (8*_ : ℝ),←mul_assoc]
    refine (mul_le_mul_of_nonneg_right g y).trans ?_
    rw [ScalarPrices.next]
    exact monotone _ _ (by omega)
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)) _)
    (spectral p).1
end Growth.MeshTests
end

/- Growth project. Displacement and functoriality of tensor powers.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PowerTracking
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ : Type} [Group Γ] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis (I → A) ℝ Q)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {U : Γ →* Rot E} {V : Γ →* Rot Q}
omit [DecidableEq I] [Fintype I] in
theorem total (s : Finset I) (v : I → ℝ) (p : ∀ i, |v i| ≤ 1)
    (m : ∀ i, 2-2*v i ≤ ε^2) : 2-2*∏ i ∈ s,v i ≤ s.card*ε^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have t : ∏ j ∈ s, v j ≤ 1 :=
      (le_abs_self _).trans (by rw [Finset.abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => p j))
    have z := mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (p i))) (sub_nonneg.mpr t)
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    linarith only [ih,z,m i]

omit [DecidableEq A] in
theorem varies (v w : I → E) (h : ∀ i, ‖v i‖ = 1) (k : ∀ i, ‖w i‖ = 1)
    (q : ∀ i, ‖v i-w i‖ ≤ ε) (p : 0 ≤ ε) :
    ‖mono b c v - mono b c w‖ ≤ Fintype.card I * ε := by
  have l (i) : |⟪v i,w i⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [h,k,one_mul])
  have t (i) : 2-2*⟪v i,w i⟫ ≤ ε^2 := by
    have e := pow_le_pow_left₀ (norm_nonneg _) (q i) 2
    rw [norm_sub_sq_real,h,k] at e
    linarith only [e]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,mono_norm,mono_norm,mono_inner,mul_pow]
  simp only [h,k,prod_const_one,one_pow]
  have y : (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card I))
  have u := total univ (fun i => ⟪v i,w i⟫) l t
  rw [card_univ] at u
  linarith only [u,mul_le_mul_of_nonneg_right y (sq_nonneg ε)]

variable [FiniteDimensional ℝ Q]

def power (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis (I → A) ℝ Q)
    (U : Γ →* Rot E) : Γ →* Rot Q where
  toFun g := liftRot b c (U g)
  map_one' := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    apply LinearEquiv.toLinearMap_injective
    apply c.toBasis.ext
    intro x
    change liftRot b c (U 1) (c x) = c x
    rw [map_one,lift_basis]
    exact mono_basis b c x
  map_mul' := by
    intro g h
    apply LinearIsometryEquiv.toLinearEquiv_injective
    apply LinearEquiv.toLinearMap_injective
    apply c.toBasis.ext
    intro x
    change liftRot b c (U (g*h)) (c x) = liftRot b c (U g) (liftRot b c (U h) (c x))
    rw [map_mul,lift_basis,lift_basis,lift_pure]
    rfl
end Growth.PowerTracking
end
@[expose] public noncomputable section
namespace Growth.PowerTracking
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ : Type} [Group Γ] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis (I → A) ℝ Q)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {U : Γ →* Rot E} {V : Γ →* Rot Q}
omit [DecidableEq D] [DecidableEq A] [DecidableEq L] in
theorem on_basis (r : Q →ₗᵢ[ℝ] W) (X : Rot W) (Y : Rot Q)
    (_p : 0 ≤ ε) (h : ∀ i, ‖X (r (c i)) - r (Y (c i))‖ ≤ ε) :
    Track r X Y (Fintype.card (I → A)*ε) := by
  intro v
  have e : X (r v) - r (Y v) =
      ∑ i, ⟪c i,v⟫ • (X (r (c i)) - r (Y (c i))) := by
    symm
    simp only [smul_sub,Finset.sum_sub_distrib]
    rw [←show ∑ i, ⟪c i,v⟫ • X (r (c i)) = X (r v) by
      simpa only [map_sum,map_smul] using congrArg (fun z => X (r z)) (c.sum_repr' v)]
    simpa only [map_sum,map_smul] using congrArg
      (fun z => (∑ i, ⟪c i,v⟫ • X (r (c i))) - r (Y z)) (c.sum_repr' v)
  rw [e,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I → A, ε*‖v‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,mul_comm ε]
      exact mul_le_mul ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [c.norm_eq_one,one_mul])) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp
end Growth.PowerTracking
end
@[expose] public noncomputable section
namespace Growth.PowerTracking
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ : Type} [Group Γ] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis (I → A) ℝ Q)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {U : Γ →* Rot E} {V : Γ →* Rot Q}
omit [DecidableEq A] in
theorem frame (e : I ≃ L) (f : F →ₗᵢ[ℝ] E) :
    ∃ g : W →ₗᵢ[ℝ] Q, ∀ x : L → D, g (a x) = mono b c (fun i => f (d (x (e i)))) := by
  let C := fun x : L → D => mono b c (fun i => f (d (x (e i))))
  have r : Orthonormal ℝ C := by
    rw [orthonormal_iff_ite]
    intro x y
    dsimp only [C]
    rw [mono_inner]
    simp only [f.inner_map_map,OrthonormalBasis.inner_eq_ite]
    rw [Equiv.prod_comp e (fun i => if x i = y i then (1:ℝ) else 0)]
    exact diag_prod x y
  let P : W →ₗ[ℝ] Q := a.toBasis.constr ℝ C
  have w : P ∘ a.toBasis = C := by funext x;exact Basis.constr_basis ..
  exact ⟨P.isometryOfOrthonormal (v:=a.toBasis) a.orthonormal (by rw [w];exact r),
    fun x => congrFun w x⟩

omit [DecidableEq D] [DecidableEq A] in
theorem carry (e : I ≃ L) (g : W →ₗᵢ[ℝ] Q)
    (w : ∀ x : L → D, g (a x) = mono b c (fun i => f (d (x (e i)))))
    (v : L → F) :
    g (mono d a v) = mono b c (fun i => f (v (e i))) := by
  let y := mono b c (fun i => f (v (e i)))
  have n : ‖y‖ = ‖mono d a v‖ := by
    rw [mono_norm]
    rw [mono_norm]
    simp only [f.norm_map]
    exact Equiv.prod_comp e (fun j => ‖v j‖)
  have t (x) : ⟪g (a x),y⟫ = ⟪a x,mono d a v⟫ := by
    rw [w]
    unfold y
    rw [real_inner_comm (mono d a v) _,real_inner_comm,mono_inner,mono_entry]
    simp only [f.inner_map_map]
    exact Equiv.prod_comp e (fun j => ⟪v j,d (x j)⟫)
  have j : ⟪g (mono d a v),y⟫ = ⟪mono d a v,mono d a v⟫ := by
    have z : ∀ x, ⟪g x,y⟫ = ⟪x,mono d a v⟫ := by
      intro x
      rw [←a.sum_repr' x,map_sum,sum_inner,sum_inner]
      simp only [map_smul,real_inner_smul_left,t]
    exact z _
  change _ = y
  rw [←sub_eq_zero,←norm_eq_zero,←sq_eq_zero_iff,norm_sub_sq_real,j,real_inner_self_eq_norm_sq,
    g.norm_map,n]
  ring
end Growth.PowerTracking
end
@[expose] public noncomputable section
namespace Growth.PowerTracking
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ : Type} [Group Γ] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis (I → A) ℝ Q)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {U : Γ →* Rot E} {V : Γ →* Rot Q}
variable [FiniteDimensional ℝ Q] [FiniteDimensional ℝ W]

theorem transfer (e : I ≃ L) (g : W →ₗᵢ[ℝ] Q)
    (w : ∀ x : L → D, g (a x) = mono b c (fun i => f (d (x (e i)))))
    (p : 0 ≤ ε) (h : Track f Y Z ε) :
    Track g (liftRot b c Y) (liftRot d a Z)
      (Fintype.card (L → D)*(Fintype.card I*ε)) := by
  apply on_basis a g _ _ (by positivity)
  intro x
  rw [w,lift_pure,lift_basis,carry b c d a e g w]
  apply varies b c _ _ (fun _ => by rw [Y.norm_map,f.norm_map,d.norm_eq_one])
    (fun _ => by rw [f.norm_map,Z.norm_map,d.norm_eq_one]) _ p
  intro i
  exact (h _).trans_eq (by rw [d.norm_eq_one,mul_one])

theorem close (U V : Rot E) (e : ‖op U-op V‖ ≤ ε) :
    ‖op (liftRot b c U)-op (liftRot b c V)‖ ≤ Fintype.card (I → A)*(Fintype.card I*ε) := by
  have p := (norm_nonneg _).trans e
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  refine on_basis c (LinearIsometry.id : Q →ₗᵢ[ℝ] Q) (liftRot b c U) (liftRot b c V)
    (by positivity) ?_
  intro x
  change ‖liftRot b c U (c x) - liftRot b c V (c x)‖ ≤ _
  rw [lift_basis,lift_basis]
  apply varies b c _ _ (fun _ => by rw [U.norm_map,b.norm_eq_one])
    (fun _ => by rw [V.norm_map,b.norm_eq_one]) _ p
  intro i
  exact ((op U-op V).le_opNorm (b (x i))).trans (by rw [b.norm_eq_one,mul_one];exact e)
end Growth.PowerTracking
end

/- Growth project. The direct sum of tensor powers through order four.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TensorTower
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
section
variable {B : I → Type} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]

def block (i : I) : B i →ₗᵢ[ℝ] PiLp 2 B where
  toFun := PiLp.single 2 i
  map_add' _ _ := PiLp.single_add _ _
  map_smul' r x := by
    apply PiLp.ext
    intro j
    by_cases e : j = i
    · subst j
      simp
    simp [e]
  norm_map' := PiLp.norm_single 2 B i

omit [DecidableEq I] in
def sum (U : ∀ i, Γ →* Rot (B i)) : Γ →* Rot (PiLp 2 B) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun i => U i g
  map_one' := by
    ext v i
    change U i 1 (v i) = v i
    rw [map_one];rfl
  map_mul' g h := by
    ext v i
    change U i (g*h) (v i) = U i g (U i h (v i))
    rw [map_mul];rfl

theorem on_block (U : ∀ i, Γ →* Rot (B i)) (g : Γ) (i) (v : B i) :
    sum U g (block i v) = block i (U i g v) :=
  LinearIsometryEquiv.piLpCongrRight_single (p:=2) (fun i => U i g) i v

omit [DecidableEq I] in
theorem close (U : ∀ i, Γ →* Rot (B i)) (g h : Γ) (p : 0 ≤ ε)
    (s : ∀ i, ‖op (U i g)-op (U i h)‖ ≤ ε) :
    ‖op (sum U g)-op (sum U h)‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ p
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((op (U i g)-op (U i h)).le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_right (s _) (norm_nonneg _))) _
end
end Growth.TensorTower
end
@[expose] public noncomputable section
namespace Growth.TensorTower
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
abbrev Tensor (A : Type) (i : Fin 5) := EuclideanSpace ℝ (Fin i.val → A)
abbrev All (A : Type) := PiLp 2 (Tensor A)

def layer (U : Γ →* Rot E) (i : Fin 5) : Γ →* Rot (Tensor A i) :=
  power b (EuclideanSpace.basisFun (Fin i.val → A) ℝ) U

def action (U : Γ →* Rot E) : Γ →* Rot (All A) := sum (layer b U)

omit [DecidableEq A] in
theorem rank : finrank ℝ (All A) = ∑ i : Fin 5, Fintype.card A ^ i.val := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ i : Fin 5, Tensor A i)).finrank_eq,Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  rw [finrank_euclideanSpace,Fintype.card_fun,Fintype.card_fin]

theorem levels (c : Window) (p : (n:ℝ) ≤ scale c.t 3000001) (u : k ≤ 4) :
    (n:ℝ)^k ≤ scale c.t 12000004 := by
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) p k
  refine v.trans ?_
  rw [scale,←Real.exp_nat_mul,←mul_assoc]
  have w : (k:ℝ) ≤ 4 := by exact_mod_cast u
  exact scale_mono (NumericalWindow.positive c.time).le (by linarith only [w])

omit [DecidableEq A] in
theorem dimension (s : NumericalWindow.Sized c) (p : (Fintype.card A:ℝ) ≤ scale c.t 3000001) :
    (finrank ℝ (All A):ℝ) ≤ (scale c.t 1000000)^200 := by
  rw [rank,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 5, scale c.t 12000004 := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_pow]
      exact levels _ p (by omega)
    _ = 5*scale c.t 12000004 := by simp
    _ ≤ scale c.t 200000000 := NumericalWindow.more s.high (by norm_num) (by norm_num)
    _ = _ := by rw [scale,scale,←Real.exp_nat_mul];norm_num;ring_nf

theorem cost (s : NumericalWindow.Sized c) (p : (n:ℝ) ≤ scale c.t 3000001) (u : k ≤ 4) :
    (n:ℝ)^k * (k:ℝ) ≤ c.B := by
  have w : (k:ℝ) ≤ 4 := by exact_mod_cast u
  rw [mul_comm,s.medium]
  exact (mul_le_mul w (levels c p u) (by positivity) (by norm_num)).trans
    ((NumericalWindow.more s.high (by norm_num)
      (by norm_num : (12000004:ℝ)+1 ≤ 12000005)).trans
        (WordScales.bound c.time (by norm_num) (by norm_num)))
end Growth.TensorTower
end
@[expose] public noncomputable section
namespace Growth.TensorTower
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
variable [FiniteDimensional ℝ W]

theorem testable (s : NumericalWindow.Sized c) (v : Action c S n R σ U)
    (w : c.z^400 ≤ n) : Testable c R σ (action b U) := by
  have p : (Fintype.card A:ℝ) ≤ scale c.t 3000001 := by
    rw [←finrank_eq_card_basis b.toBasis];exact v.dim
  refine ⟨dimension s p,?_⟩
  intro g x h y e
  have f := v.agree w g x h y e
  have z := c.pos
  apply TensorTower.close _ _ _ (by positivity)
  intro i
  apply le_trans (PowerTracking.close b (EuclideanSpace.basisFun (Fin i.val → A) ℝ) _ _ f)
  rw [←mul_assoc,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have k : (c.B:ℝ) ≤ c.z := Nat.cast_le.mpr c.base
  apply le_trans (mul_le_mul_of_nonneg_right ((cost s p (by omega : i.val ≤ 4)).trans k)
    (inv_pos.mpr (pow_pos z 400)).le)
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←pow_succ']
  exact c.mono (by decide)

theorem track (s : NumericalWindow.Sized c) (p : (finrank ℝ F:ℝ) ≤ scale c.t 3000001)
    (w : Fintype.card L ≤ 4) (f : F →ₗᵢ[ℝ] E) (U : Γ →* Rot E) :
    ∃ g : W →ₗᵢ[ℝ] (All A), ∀ x Z ε, 0 ≤ ε → Track f (U x) Z ε →
      Track g (action b U x) (liftRot d a Z) (c.B*ε) := by
  let i : Fin 5 := ⟨Fintype.card L,by omega⟩
  let e : Fin i.val ≃ L := (Fintype.equivFin L).symm
  let t := EuclideanSpace.basisFun (Fin i.val → A) ℝ
  obtain ⟨g,r⟩ := frame b t d a e f
  refine ⟨(block (B:=Tensor A) i).comp g,?_⟩
  intro x Z ε l h v
  have y : (Fintype.card D:ℝ) ≤ scale c.t 3000001 := by
    rw [←finrank_eq_card_basis d.toBasis];exact p
  have u : (Fintype.card (L → D):ℝ)*(Fintype.card (Fin i.val)*ε) ≤ c.B*ε := by
    rw [←mul_assoc,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (cost s y w) l
  have z := (PowerTracking.transfer b t d a e g r l h).relax u v
  change ‖sum (layer b U) x (block i (g v)) - block i (g (liftRot d a Z v))‖ ≤ _
  rw [on_block,←map_sub,(block (B:=Tensor A) i).norm_map]
  exact z
end Growth.TensorTower
end

/- Growth project. Almost invariant low rank spaces in small powers become pointwise fixed.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TensorWindows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
open TensorTower (action All)
open ScalarPrices FieldWindow MarkedWindows SuccessiveOrbits
open MatchingAlphabet CommonActions SplittingTimes
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]
  {X Y₀ Y₁ : Finset (Rot F)} {i j h r l m : ℕ} {J K : F →L[ℝ] F}
  {H : Submodule ℝ E} {ξ : ℕ → Γ} {Z₀ : Rot F} {P : Submodule ℝ W}
omit [FiniteDimensional ℝ F] in
structure Follows (c : Window) (i h : ℕ) (X Y : Finset (Rot F)) : Prop where
  words : ∀ U ∈ Y, ∃ V ∈ X^c.B, ‖op U-op V‖ ≤ tolAt c i (level h+101)
  tensor : ∀ {L D W : Type} [Fintype L] [Fintype D] [DecidableEq L] [DecidableEq D]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W),
    Fintype.card L ≤ 4 → ∀ l : ℕ, level h+100 ≤ l → l ≤ 90000000 →
      ∀ P : Submodule ℝ W, (finrank ℝ P:ℝ) ≤ scale c.t 2500000 →
        Fixed X (liftRot d a) P.starProjection (tolAt c i l) →
        ∀ U ∈ Y, ∀ x ∈ P, ‖liftRot d a U x-x‖ ≤ tolAt c i (l+3)*‖x‖

theorem cheap (c : Window) (i) (u : l ≤ 90000000) :
    tolAt c i (l+1) ≤ OrbitWindow.cut c ∧
      tolAt c i l+(OrbitWindow.gain c + c.B*tolAt c i (l+1)) ≤ tolAt c i (l+3) := by
  refine ⟨(brief _ _ (by omega)).trans (inv_anti₀ (pow_pos c.pos _) (c.mono (by decide))),?_⟩
  have b : OrbitWindow.gain c ≤ tolAt c i 0 := by
    rw [tolAt,pow_zero,one_div]
    refine inv_anti₀ (Nat.cast_pos.mpr (hp ..)) ?_
    exact_mod_cast (upper c i).trans (c.up (by decide : 51 ≤ 100))
  rw [ScalarPrices.next]
  have e := b.trans (monotone c i (Nat.zero_le l))
  have y := plus' c i (by omega : l ≤ l+1+1)
  linarith only [e,y]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem two (g : 0 ≤ δ) (h : 0 ≤ ε) (t : Track f Y Z δ) (q : Track f Y Z₀ ε) :
    ‖op Z-op Z₀‖ ≤ δ+ε := by
  have p (s : ℝ) (A : Rot F) (d : Track f Y A s) (w : F) :
      ‖f (A w)-Y (f w)‖ ≤ s*‖w‖ := by rw [norm_sub_rev];exact d _
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg g h)
  intro v
  change ‖Z v - Z₀ v‖ ≤ _
  rw [←f.norm_map (Z v-Z₀ v),map_sub,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y (f v)) _).trans (add_le_add (p _ _ t _) (q _))
end Growth.TensorWindows
end
@[expose] public noncomputable section
namespace Growth.TensorWindows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
open TensorTower (action All)
open ScalarPrices FieldWindow MarkedWindows SuccessiveOrbits
open MatchingAlphabet CommonActions SplittingTimes
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]
  {X Y₀ Y₁ : Finset (Rot F)} {i j h r l m : ℕ} {J K : F →L[ℝ] F}
  {H : Submodule ℝ E} {ξ : ℕ → Γ} {Z₀ : Rot F} {P : Submodule ℝ W}
theorem follow (s : NumericalWindow.Sized c)
    (g : Common c S n m R σ U (action b U) H ξ i r)
    (w : Arena c R U H ξ i r f J K h)
    (low : r ≤ j) (high : j < r+32)
    (x : Correspond U f (orbitAt c R ξ j) X J K (tolAt c i (level h+99)))
    (y : Correspond U f (orbitAt c R ξ (j+1)) Y₀ J K (tolAt c i (level h+99))) :
    Follows c i h X Y₀ := by
  constructor
  · intro T t
    obtain ⟨z,u,p⟩ := y.right _ t
    have v := g.endAt.list.sub g.input.first (by omega : j ≤ j+1) (by omega) (g.endAt.bound high)
    obtain ⟨A,q,e⟩ := QuietSupply.long x (v u)
    refine ⟨A,q,(two y.pos (mul_nonneg (bp c).le x.pos) p e).trans ?_⟩
    rw [ScalarPrices.next]
    linarith only [plus c i (by omega : level h+99 ≤ level h+99+1),ep c i (level h+99+1)]
  intro L D W _ _ _ _ _ _ _ d a l k start finish P size almost T t v hv
  obtain ⟨u,hg⟩ := TensorTower.track b d a s w.high l f U
  have bound : c.B*tolAt c i (level h+99) ≤ tolAt c i k := by
    rw [ScalarPrices.next]
    exact monotone _ _ start
  have st : CornerBounds.Stays (action b U) ((P.map u.toLinearMap).starProjection)
      (orbitAt c R ξ j) (tolAt c i (k+1)) := by
    intro z hz
    obtain ⟨B,v,e⟩ := x.left _ hz
    rw [←lift_projection]
    exact (Shadows.commutator (hg z _ _ x.pos e) (mul_nonneg (bp c).le x.pos)
      P.starProjection_norm_le (almost _ v)).trans
        ((show tolAt c i k+2*(c.B*tolAt c i (level h+99)) ≤ tolAt c i k+2*tolAt c i k by
          linarith only [bound]).trans (plus c i le_rfl))
  obtain ⟨z,hz,e⟩ := y.right _ t
  have a₀ := g.small_images low high _ _ (by rw [map_rank];exact size) (ep ..).le
    (cheap c i finish).1 st z hz
  exact ((hg z _ _ y.pos e).on_part a₀
    (Submodule.starProjection_eq_self_iff.mpr ⟨v,hv,rfl⟩)).trans
      (mul_le_mul_of_nonneg_right ((add_le_add_left bound _).trans (cheap c i finish).2)
        (norm_nonneg _))
end Growth.TensorWindows
end
@[expose] public noncomputable section
namespace Growth.TensorWindows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
open TensorTower (action All)
open ScalarPrices FieldWindow MarkedWindows SuccessiveOrbits
open MatchingAlphabet CommonActions SplittingTimes
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]
  {X Y₀ Y₁ : Finset (Rot F)} {i j h r l m : ℕ} {J K : F →L[ℝ] F}
  {H : Submodule ℝ E} {ξ : ℕ → Γ} {Z₀ : Rot F} {P : Submodule ℝ W}
structure Valid (c : Window) (i h : ℕ) (X : Finset (Rot F)) (J K : F →L[ℝ] F) : Prop where
  layer : LayerCosts.Layer c (finrank ℝ F)
  age : h ≤ 2
  field : ScalarList J K
  alpha : Alphabet X
  linear : ∀ T ∈ X, MatchingAlphabet.Linear J K T
  strict : Strict X J K c i h
  spread : QuietSupply.Spread c X (tolAt c i (level h+160))

def Solved (c : Window) (i h : ℕ) (X : Finset (Rot F)) (J K : F →L[ℝ] F) :=
  ∃ P law, Record X P J K law (LawLength.lengthAt c i h) c.t ∧
    Fixed X id P.starProjection (tolAt c i (level h+160))

def Goal :=
  ∀ (c : Window) (i h : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (J K : F →L[ℝ] F) (X Y Z : Finset (Rot F)),
    Valid c i h X J K → Valid c i h Y J K → Valid c i h Z J K →
      Follows c i h X Y → Follows c i h Y Z → Solved c i h X J K

variable [FiniteDimensional ℝ Q]

theorem valid (s : NumericalWindow.Sized c)
    (g : Common c S n m R σ U V H ξ i r) (w : Arena c R U H ξ i r f J K h)
    (lo : start r h+3 ≤ j) (hi : j ≤ start r h+10) :
    ∃ X, Correspond U f (orbitAt c R ξ j) X J K (tolAt c i (level h+99)) ∧
      Valid c i h X J K := by
  obtain ⟨X,t,u⟩ := w.alph j lo hi
  exact ⟨X,t,⟨s,w.low,w.high⟩,w.stage,w.units,t.alpha,t.linear,u,
    LocalTests.spread s g w lo hi t⟩

variable {Y₄ : Finset G}

theorem finish (s : NumericalWindow.Sized c)
    (g : Common c S n m R σ U (action b U) H ξ i r)
    (res : ResistantSet.Resistant Y₄ c.t) (sub : Y₄ ⊆ S^(c.z^10)) (ne : Y₄.Nonempty) (goal : Goal) :
    False := by
  obtain ⟨h,F,_,_,_,f,J,K,w,v⟩ := CommonActions.labels s g sub ne
  have : Nontrivial F := finrank_pos_iff.mp (Nat.cast_pos.mp ((scale_pos ..).trans_le w.low))
  obtain ⟨X,x,t⟩ := valid s g w (j:=start r h+4) (by omega) (by omega)
  obtain ⟨B,y,a⟩ := valid s g w (j:=start r h+5) (by omega) (by omega)
  obtain ⟨Z,z,u⟩ := valid s g w (j:=start r h+6) (by omega) (by omega)
  have st := w.stage
  have p := follow b s g w (j:=start r h+4) (by unfold start;omega) (by unfold start;omega) x y
  have q := follow b s g w (j:=start r h+5) (by unfold start;omega) (by unfold start;omega) y z
  obtain ⟨P,μ,d,e⟩ := goal c i h F J K X B Z t a u p q
  exact LocalTests.excludes s g w v res le_rfl (by omega) x d e
end Growth.TensorWindows
end
@[expose] public noncomputable section
namespace Growth.TensorWindows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters PowerTracking
open OrbitWindow LabelCaps LogCosts ProjectionPrices
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E F Q W Γ G : Type} [Group Γ] [Group G] {I L D A : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A]
  [DecidableEq I] [DecidableEq L] [DecidableEq D] [DecidableEq A]
  (b : OrthonormalBasis A ℝ E)
  (d : OrthonormalBasis D ℝ F) (a : OrthonormalBasis (L → D) ℝ W)
  {f : F →ₗᵢ[ℝ] E} {ε δ x y : ℝ} {Z : Rot F} {Y : Rot E}
  {S : Finset G} {R : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {c : Window} {n k : ℕ}
open TensorTower (action All)
open ScalarPrices FieldWindow MarkedWindows SuccessiveOrbits
open MatchingAlphabet CommonActions SplittingTimes
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]
  {X Y₀ Y₁ : Finset (Rot F)} {i j h r l m : ℕ} {J K : F →L[ℝ] F}
  {H : Submodule ℝ E} {ξ : ℕ → Γ} {Z₀ : Rot F} {P : Submodule ℝ W}
open StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open scoped LabelledMotion
variable {R₀ : Finset (Word G E)} {T₀ : Finset G}

theorem no_model (model : Model c S n k m j E R₀)
    (res : ResistantSet.Resistant T₀ c.t) (sub : T₀ ⊆ S^(c.z^10)) (ne : T₀.Nonempty)
    (goal : Goal) : False := by
  let b := stdOrthonormalBasis ℝ E
  have s := model.sized
  have t := TensorTower.testable b s model.action model.room
  obtain ⟨H,ξ,i,r,g⟩ := model.common _ t
  exact finish b s g res sub ne goal
end Growth.TensorWindows
end
