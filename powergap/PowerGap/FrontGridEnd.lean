/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridUse

/-! The two uniform conjugate counts under the original pair of covered-product estimates. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}


def CountAt (D T : Finset (Rot E)) (η : ℝ) (t k b : ℕ) :=
  ∀ X, LightAt X t k →
    AtMost (D^windowN t 22710000 η) T (heightN t 22700000) X →
    ∀ A : Finset (Rot E), (∀ Y ∈ A, AtMost (D^windowN t 22710000 η) T
      (heightN t 22700000) Y) →
    UDSeparated A (2*gridTheta t) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A.card ≤ C.card*2^(finrank ℝ E*t^b)

def BothCounts (D T : Finset (Rot E)) (η : ℝ) (t : ℕ) :=
  CountAt D T η t 13200000 9480004 ∧ CountAt D T η t 11500000 20020004

theorem FieldDesign.both_counts (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1506598 4506600) (b : r ≤ t) :
    BothCounts (relatives s B) T η t := by
  constructor
  · intro X f x A w sep
    exact m.count_light z g (cp.long_bill b z.big z.high z.dim) f x w sep
  intro X f x A w sep
  exact m.count_light z g (old.middle_bill a z.big z.high z.dim) f x w sep

theorem FieldData.counts [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1506598 4506600) (b : r ≤ t) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η ∧
      BothCounts (relatives s B) T η t := by
  obtain ⟨T,Q,law,m⟩ := z.design
  exact ⟨T,Q,law,m,m.both_counts z g old a cp b⟩

end Front
end BGT.Gap.Power.Rotations
