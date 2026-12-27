/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectRebase
public import PowerGap.RotationDistance

/-! A maximal family with no immediate returns. -/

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

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


theorem return_net [Nontrivial E] (s : ScalarList J K) (D : Finset (Rot E)) :
    ∃ A ⊆ D, ThinFamily A id J ∧ ∀ X ∈ D, ∃ Y ∈ A, 1/100 < bias J (Y⁻¹*X) := by
  let test (a : Finset (Rot E)) := ThinFamily a id J
  have ok : (D.powerset.filter test).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [test,ThinFamily]⟩⟩
  obtain ⟨a,ha,m⟩ := exists_max_image _ Finset.card ok
  obtain ⟨p,q⟩ := mem_filter.mp ha
  have r := mem_powerset.mp p
  refine ⟨a,r,q,?_⟩
  intro X x
  by_contra! low
  have h : X ∉ a := by
    intro e
    have k := low X e
    rw [inv_mul_cancel,bias,map_one,ctau_one (field_skew s).1,norm_one] at k
    norm_num at k
  have b : insert X a ∈ D.powerset.filter test := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset x r),?_⟩
    intro Y y Z z n
    rcases mem_insert.mp y with rfl|u <;> rcases mem_insert.mp z with rfl|v
    · exact (n rfl).elim
    · have g := bias_reverse s (Z⁻¹*Y)
      rw [mul_inv_rev,inv_inv] at g
      exact g.le.trans (low _ v)
    · exact low _ u
    exact q _ u _ v n
  have a₀ := m _ b
  rw [card_insert_of_notMem h] at a₀
  omega

end Front
end BGT.Gap.Power.Rotations
