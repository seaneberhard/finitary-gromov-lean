/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandLabels

/-! Count an indexed family by its corrected actions. -/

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


theorem FieldDesign.band_packing [DecidableEq ι] {Ω : Type}
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ))
    (U : Finset Ω) (W : Ω → Rot E) (g : Ω → BandGroup e π₀)
    (w : ∀ i ∈ U, AtMost ((relatives s B)^windowN t 22710000 η)
      T (heightN t 22700000+heightN t 22700000) (W i))
    (tr : ∀ i ∈ U, Tracks e π₀ (W i) (g i) (2*(tower t 22712000)⁻¹))
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2*plan.η < ‖op (W i)-op (W j)‖) :
    U.card < 2^(plan.q 0) := by
  have dim := (finrank_eq_card_basis e.toBasis).symm
  have : Nonempty ι := Fintype.card_pos_iff.mp
    ((Nat.zero_le _).trans_lt (z.high.trans_eq dim.symm))
  have a (i) (x : i ∈ U) (j) (y : j ∈ U) (h : i ≠ j) :=
    corrected_separation z.big z.dim fit (tr i x) (tr j y) (sep _ x _ y h)
  have inj : Set.InjOn g (U:Set Ω) := by
    intro i x j y r
    by_contra ne
    have b := a i x j y ne
    rw [r,sub_self,norm_zero] at b
    exact plan.eta.not_gt b
  have v : HasLifts e π₀ (U.image g) ((relatives s B)^windowN t 22710000 η)
      T (heightN t 22700000+heightN t 22700000) (2*(tower t 22712000)⁻¹) := by
    intro h t
    obtain ⟨i,x,rfl⟩ := mem_image.mp t
    exact ⟨W i,w i x,tr _ x⟩
  obtain ⟨sub,one,rev⟩ := reverse_in (U.image g)
  rw [← card_image_of_injOn inj]
  refine plan.ascend dim miss one rev (m.band_cap z fit (v.sym ?_)) sub ?_
  · have := tower_pos t 22712000;positivity
  intro x hx y hy ne
  obtain ⟨i,p,rfl⟩ := mem_image.mp hx
  obtain ⟨j,q,rfl⟩ := mem_image.mp hy
  exact a i p j q (fun h => ne (congrArg g h))

end Front
end BGT.Gap.Power.Rotations
