/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelAtoms

/-! A single short comparison law works for all path choices at once. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem TravelLaw.weaken (r : TravelLaw μ D Q J K k δ) (b : δ ≤ ε) :
    TravelLaw μ D Q J K k ε :=
  ⟨r.pos.trans b,fun X v => StableTest.weaken (r.left X v) le_rfl b,
    fun V m X v => StableTest.weaken (r.localTest V m X v) le_rfl b⟩

theorem FieldDesign.travel (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) :
    ∃ μ, LawWords μ (relatives s B) (windowN t 22716000 η) ∧
      TravelLaw μ ((relatives s B)^windowN t 22712000 η) Q J K (t^10)
        (tower t 22713000)⁻¹ := by
  have a := z.big
  have one := rel_one (R:=B) z.ne
  obtain ⟨μ,w,h⟩ := travel_atoms z.big z.dim one η
  have o : t^10 ≤ t^13350000 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : LeftMoments law Q J K (t^10) (tower t 22820000)⁻¹ := by
    intro V v I _ ord
    exact m.test V v (ord.trans o)
  have d : 0 ≤ travelCost t := by
    have := tower_pos t 22714000
    unfold travelCost
    positivity
  exact ⟨μ,w,(travel_law (fun _ x => word_inv (relatives_inv s B) x)
    (fun _ r => pow_subset_pow_right one (window_base t _ _) (m.atom one r))
    e h d (inv_nonneg.mpr (tower_pos _ _).le)).weaken (travel_accuracy a)⟩

end Front
end BGT.Gap.Power.Rotations
