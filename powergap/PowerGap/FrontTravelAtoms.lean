/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelSpan

/-! A law supported on actual words with approximate invariance under every shorter word. -/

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


def LawWords (μ : Law E) (D : Finset (Rot E)) (n : ℕ) : Prop :=
  ∀ r ∈ μ.atoms, r.2 ∈ D^n

theorem travel_atoms (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (one : 1 ∈ D) (η : ℝ) :
    ∃ μ, LawWords μ D (windowN t 22716000 η) ∧
      ∀ X ∈ D^(windowN t 22712000 η), StableTest μ X (t^10) (travelCost t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 22714000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 22714000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=travelSteps t (finrank ℝ E)) (a:=0)
    (D^(windowN t 22712000 η)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,fun X x => stable_basic m ep.le ep.le x _⟩
  intro r hr
  obtain ⟨k,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ k).trans (travel_span big dim η)) v

end Front
end BGT.Gap.Power.Rotations
