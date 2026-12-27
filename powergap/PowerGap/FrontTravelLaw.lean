/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMixedLaw

/-! Moment comparison for every allowed path, with linear accumulation of errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]


structure TravelLaw (μ : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (k : ℕ) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  left : ∀ X, Admissible Q J K X → StableTest μ X k δ
  localTest : ∀ V ∈ D, ∀ X, Admissible Q J K X → StableTest μ (V*X*V⁻¹) k δ

theorem travel_law (inv : ∀ U ∈ D, U⁻¹ ∈ D) (z : ∀ r ∈ ν.atoms, r.2 ∈ D)
    (h : LeftMoments ν Q J K k ε) (m : ∀ X ∈ D, StableTest μ X k δ)
    (p : 0 ≤ δ) (r : 0 ≤ ε) :
    TravelLaw μ D Q J K k (4*δ+ε) := by
  have a (X : Rot E) (v : Admissible Q J K X) : StableTest μ X k (δ+ε+δ) :=
    StableTest.transfer (ν:=ν) (h X v) fun i hi => m _ (z i hi)
  refine ⟨by positivity,fun X v => StableTest.weaken (a X v) le_rfl (by linarith),?_⟩
  intro V hv X v
  exact StableTest.weaken (StableTest.mul (StableTest.mul (m _ hv) (a X v)) (m _ (inv V hv)))
    le_rfl (by linarith)

theorem TravelLaw.path (m : TravelLaw μ D Q J K k δ) (v : RotationPath D Q J K n X) :
    StableTest μ X k ((n:ℝ)*δ) := by
  induction v with
  | start =>
    intro I _ ord z w l r
    simp only [one_mul,sub_self,abs_zero,Nat.cast_zero,zero_mul]
    exact le_rfl
  | @step V n U X a b _ ih =>
    refine StableTest.weaken (StableTest.mul (m.localTest V a X b) ih) le_rfl ?_
    push_cast
    linarith

end Front
end BGT.Gap.Power.Rotations
