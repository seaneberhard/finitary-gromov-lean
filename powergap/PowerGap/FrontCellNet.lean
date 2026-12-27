/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCellCount

/-! Maximal separated conjugates and the resulting loss in cardinality. -/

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
variable {plan : BandPlan (finrank ℝ E) n}


theorem FieldDesign.cell_net (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22700000) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22700000) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (p : 0 ≤ ρ) (sm : 2*ρ ≤ cellRadius E) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), UDSeparated C ρ ∧
      A₁.card ≤ C.card*2^(plan.q 0) := by
  let f (Y : Rot E) := Y*X*Y⁻¹
  obtain ⟨C,u,a,e⟩ := ud.net (A₁.image f) p
  refine ⟨C,u,a,?_⟩
  let V (Z : Rot E) := A₁.filter fun Y => ‖op (f Y)-op Z‖ ≤ ρ
  have h (Z) : V Z ⊆ A₁ := filter_subset _ _
  have g (Z : Rot E) : (V Z).card ≤ 2^(plan.q 0) := by
    apply le_of_lt
    refine m.cell_count z fit bands v (fun _ j => w _ (h Z j))
      (fun _ j _ i => sep _ (h Z j) _ (h Z i)) ?_
    intro R r S s
    refine (norm_sub_le_norm_sub_add_norm_sub (op (f R)) (op Z) (op (f S))).trans ?_
    rw [norm_sub_rev (op Z)]
    exact (add_le_add (mem_filter.mp r).2 (mem_filter.mp s).2).trans
      ((two_mul ρ).symm.le.trans sm)
  have sub : A₁ ⊆ C.biUnion V := by
    intro Y y
    obtain ⟨Z,l,t⟩ := e _ (mem_image_of_mem f y)
    exact mem_biUnion.mpr ⟨Z,l,mem_filter.mpr ⟨y,t⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun Z _ => g Z).trans_eq (by rw [sum_const,smul_eq_mul])))

end Front
end BGT.Gap.Power.Rotations
