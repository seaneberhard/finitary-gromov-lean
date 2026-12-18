/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CappedLoss

/-! A mean-loss criterion implying the conditional exponent. The criterion only asks for continuous orbit means under distributions on the specified finite support. -/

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

variable [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F]

variable [DecidableEq (Rot F)] {I : Type} [Finite I] {u : Finset I} {B : I → Rot F}

def FitsOrbit (ν : Law F) (x : F) (f : F → F) : Prop :=
  Continuous f ∧ ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x

def FitsBasis (t : ℕ) (ν : Law F) : Prop :=
  ∀ b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∃ (M : Finset (Fin (finrank ℝ F))),
    (M.card:ℝ) ≤ dR F*(1/16) ∧ ∀ i ∉ M, ∃ f : F → F,
      FitsOrbit ν (b i) f ∧ (∫ g, cappedLoss t g (f g) ∂stdGaussian F) ≤ invPower t 2

theorem FitsBasis.disperses (r : t^293998 ≤ finrank ℝ F) (h : WeakLaw big k P ν)
    (a : FitsBasis t ν) : BasisDisperses big k P := by
  intro b
  obtain ⟨M,z,d⟩ := a b
  refine ⟨M,z,fun i hi => ?_⟩
  obtain ⟨f,⟨hf,c⟩,m⟩ := d i hi
  exact (capped_reach r (b.orthonormal.norm_eq_one i) h f hf c m).disperses

def MeanObstruction (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I F : Type) (_ : Finite I) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : Nontrivial F)
    (_ : MeasurableSpace F) (_ : BorelSpace F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset I) (B : I → Rot F) (ν : Law F),
    WeakFamily big k u B ∧ WeakLaw big k (relatives u B) ν ∧ ¬ FitsBasis t ν

theorem mean_obstruction (p : WeakObstruction t) : MeanObstruction t := by
  obtain ⟨big,I,F,a,b,c,d,e,k,u,B,h,z⟩ := p
  let := weak_nontrivial big h.rank
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨ν,w⟩ := h.make_law
  exact ⟨big,I,F,a,b,c,d,inferInstance,inferInstance,inferInstance,e,k,u,B,ν,h,w,
    fun fit => z (fit.disperses h.rank w)⟩

theorem from_means (h : ∀ᶠ t : ℕ in atTop, ¬ MeanObstruction t) : RotationSaving :=
  from_weak (h.mono fun _ v r => v (mean_obstruction r))

universe u

theorem mean_necessary
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, MeanObstruction t :=
  fun h => bad (gain_of_rotations (from_means h))

end Sketch
end BGT.Gap.Power.Rotations
