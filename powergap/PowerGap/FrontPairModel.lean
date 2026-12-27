/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontActual

/-! Testing a two-summand model. Identity on the small summand appears without paying for matrix entries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y : ℕ} {t : Finset I}

abbrev twoParts (P : Submodule ℝ E) : Model E :=
  (Model.single P).combine (Model.single Pᗮ)

abbrev twoInputs (D : I → Rot P) (T : I → Rot Pᗮ) (i : I) : (twoParts P).Letters :=
  (Model.single P).union (Model.single Pᗮ) (fun _ => D i) (fun _ => T i)

def Quiet (P : Submodule ℝ E) (U : Rot E) (δ : ℝ) :=
  ∃ X : Rot P, ud U (pair P X 1) ≤ δ

theorem two_quiet (small : finrank ℝ Pᗮ ≤ q) {Y : (twoParts P).Letters}
    (h : ∀ j, Flag s (twoParts P) (twoInputs D T) q j → ud (Y j) 1 ≤ η) :
    Quiet P ((twoParts P).act Y) η := by
  have a := h (.inr ()) (.inl small)
  refine ⟨Y (.inl ()),?_⟩
  change ‖op (pair P (Y (.inl ())) (Y (.inr ()))) - op (pair P (Y (.inl ())) 1)‖ ≤ _
  exact pair_bound (by rw [sub_self,norm_zero]; exact le_trans (norm_nonneg _) a) a

theorem Force.two [Finite I] (h : Force s B q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (cost : 2*r ≤ finrank ℝ E) (u : Follows t B Z P D δ) (v : Follows t B Z Pᗮ T δ)
    (pos : 0 ≤ δ) (fit : 2*δ ≤ ρ) :
    ¬ Capped t (twoParts P) (twoInputs D T) q p (finrank ℝ E*y) := by
  refine h.2 t sub _ Z _ ?_ ?_
  · change Fintype.card (Unit ⊕ Unit) * r ≤ _
    rw [Fintype.card_sum,Fintype.card_unit]
    exact cost
  intro i hi
  exact (assemble_price u v pos hi).trans fit


end Front
end BGT.Gap.Power.Rotations
