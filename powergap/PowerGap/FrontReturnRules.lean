/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnDisk

/-! The high-bias hypothesis and its consequences for short families. -/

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


def HighLaw (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 150000*n), 1/100 < bias J X → 1-bias J X ≤ 1/10^28

structure FamilyRules (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop where
  first : ∀ Y ∈ A, ∀ X ∈ A, 1/100 < bias J (Y⁻¹*X) → 1-bias J (Y⁻¹*X) ≤ 1/10^28
  safe : ReturnFamily J (heightN t 22000000) (t^13200000) (invPower t 24000) A id

omit [DecidableEq (Rot E)]

theorem FamilyRules.restrict (h : FamilyRules J t A₁) (a : A₂ ⊆ A₁) :
    FamilyRules J t A₂ :=
  ⟨fun _ u _ v => h.first _ (a u) _ (a v),fun _ u _ v => h.safe _ (a u) _ (a v)⟩

theorem FamilyRules.thin [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11)) :
    ∃ B ⊆ A₁, ThinFamily B id J ∧ A₁.card ≤ B.card*2^84 := by
  obtain ⟨A,a,b,c⟩ := return_net s A₁
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => 1/100 < bias J (V⁻¹*X)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  have f (V : Rot E) (v : V ∈ A) : (C V).card ≤ 2^84 := by
    have u : C V ⊆ A₁ := filter_subset _ _
    exact return_cap (Z:=V) s (fun _ x _ y => e _ (u x) _ (u y))
      (fun _ x => h.first V (a v) _ (u x) (mem_filter.mp x).2)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum f).trans_eq (by rw [sum_const,smul_eq_mul])

end Front
end BGT.Gap.Power.Rotations
