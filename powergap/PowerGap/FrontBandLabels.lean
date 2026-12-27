/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandCap

/-! Preserve separated labels in the corrected representation. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}


theorem reverse_in {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    S ⊆ withReverse S ∧ 1 ∈ withReverse S ∧ ∀ x ∈ withReverse S, x⁻¹ ∈ withReverse S := by
  refine ⟨fun _ a => mem_insert_of_mem (mem_union_left _ a),mem_insert_self _ _,?_⟩
  intro x h
  rcases mem_insert.mp h with rfl|h
  · rw [inv_one];exact mem_insert_self _ _
  apply mem_insert_of_mem
  rcases mem_union.mp h with j|j
  · exact mem_union_right _ (Finset.mem_inv.mpr ⟨x,j,rfl⟩)
  obtain ⟨y,v,rfl⟩ := Finset.mem_inv.mp j
  rw [inv_inv];exact mem_union_left _ v

omit [DecidableEq (Rot E)] [DecidableEq (BandGroup e π₀)] in
theorem corrected_separation (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (fit : plan.FitsCell t)
    (h : Tracks e π₀ X g₁ (2*(tower t 22712000)⁻¹))
    (l : Tracks e π₀ Y g₂ (2*(tower t 22712000)⁻¹))
    (s : 2*plan.η < ‖op X-op Y‖) :
    plan.η < ‖bandOp e π₀ g₁-bandOp e π₀ g₂‖ := by
  have a := cell_correction big dim (height_pos t 22700000)
  rw [Nat.cast_one,one_mul] at a
  have p : 0 ≤ 2*(tower t 22712000)⁻¹ := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (tower_pos _ _).le)
  have b := matrix_compare ((h.norm p).trans a) ((l.norm p).trans a)
  linarith only [s,b,fit.2.2.2.1,plan.eta]

end Front
end BGT.Gap.Power.Rotations
