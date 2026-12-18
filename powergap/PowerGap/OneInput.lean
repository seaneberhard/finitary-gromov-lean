/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CappedCut

/-! Every remaining obstruction can be witnessed by one unit input. The radius budget, mixing assertions and cardinality constraints have already been accounted for. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 600001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

def kept (ν : Law F) (t : ℕ) (x : F) (M : F ⊗[ℝ] F) (T : Submodule ℝ F) :=
  projected Tᗮ (boosted t (transverse ν (temp t) x M))

structure Selected (big : 600001 ≤ t) (k : ℕ) (u : Finset A) (B : A → Rot F)
    (ν : Law F) (x : F) (M : F ⊗[ℝ] F) (T : Submodule ℝ F) : Prop where
  family : WeakFamily big k u B
  law : WeakLaw big k (relatives u B) ν
  unit : ‖x‖ = 1
  cut : MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) x M)) T
  removed : meanSq (projected T (transverse ν (temp t) x M)) ≤ invPower t 2500
  smooth : SmoothField big k (relatives u B) (kept ν t x M T)
  loss : invPower t 2 < ∫ g, cappedLoss t g (fieldAt ν (temp t) x M g) ∂stdGaussian F

theorem WeakFamily.select [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (bad : ¬ FitsBasis t ν) :
    ∃ x M T, Selected big k u B ν x M T := by
  let e := stdOrthonormalBasis ℝ F
  let : NeZero (finrank ℝ F) := ⟨(finrank_pos (R := ℝ) (M := F)).ne'⟩
  obtain ⟨M,fix⟩ := penalty_exists e ν (temp_pos big)
  obtain ⟨s,z,y⟩ := a.boost_inputs law fix
  rw [Fintype.card_fin] at z
  by_contra no
  refine bad ⟨e,s,z,fun i hi => ?_⟩
  have p := e.orthonormal.norm_eq_one i
  obtain ⟨T,h,m⟩ := y i hi
  refine ⟨_,field_fit ν (temp_pos big) p.le M,le_of_not_gt fun l => ?_⟩
  exact no ⟨_,_,_,a,law,p,h,m,h.smooth_boost law p.le fix,l⟩

def SingleObstruction (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (A F : Type) (_ : Finite A) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : Nontrivial F)
    (_ : MeasurableSpace F) (_ : BorelSpace F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset A) (B : A → Rot F) (ν : Law F) (x : F) (M : F ⊗[ℝ] F)
    (T : Submodule ℝ F), Selected big k u B ν x M T

theorem single_obstruction (p : MeanObstruction t) : SingleObstruction t := by
  obtain ⟨big,A,F,a,b,c,d,e,f,g,h,k,u,B,ν,family,law,bad⟩ := p
  obtain ⟨x,M,T,m⟩ := family.select law bad
  exact ⟨big,A,F,a,b,c,d,e,f,g,h,k,u,B,ν,x,M,T,m⟩

theorem from_single (h : ∀ᶠ t : ℕ in atTop, ¬ SingleObstruction t) : RotationSaving :=
  from_means (h.mono fun _ v r => v (single_obstruction r))

universe u

theorem single_necessary
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, SingleObstruction t :=
  fun h => bad (gain_of_rotations (from_single h))

end Sketch
end BGT.Gap.Power.Rotations
