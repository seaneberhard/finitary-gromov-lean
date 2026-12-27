/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBaseRank
public import PowerGap.RankAllowance
public import PowerGap.ConjugateMoments

/-! The original law with the adjusted moment order. -/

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


theorem FieldDesign.adjusted (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) : MomentLaw law u Q J K := by
  intro V v I _ r x y z w
  exact (m.test V v (r.trans (a.order_high.trans
    (Nat.pow_le_pow_right (by have := a.big; omega) (by decide)))) x y z w).trans a.fee

theorem FieldDesign.diffs (m : FieldDesign t p D T J K Q law η)
    (one : 1 ∈ D) (sym : D⁻¹=D) {x : Mark E} (h : x ∈ (symLaw law).atoms) :
    x.2 ∈ D^(2*reachField η (tower t 22830000)) := by
  obtain ⟨k,u,l⟩ := m.short
  obtain ⟨b,c⟩ := mem_marks.mp (sym_short sym u h)
  exact pow_subset_pow_right one (b.trans (Nat.mul_le_mul_left 2 l)) c

theorem FieldDesign.short_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) (high : t^53999000 < finrank ℝ E)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1) :
    (symLaw law).mean (scaledErrors u 1 2 (units4 J K) M N) ≤ 1/2 := by
  have v := a.floor_log
  have i : power u (Nat.log u (finrank ℝ E)) ≤ dR E :=
    Nat.cast_le.mpr (Nat.pow_log_le_self u a.dim_pos.ne')
  have r : dR Q ≤ power u (Nat.log u (finrank ℝ E)-2000) :=
    Nat.cast_le.mpr (a.rank high m.rank)
  have f := rank_allowance (s:=Nat.log u (finrank ℝ E)-3000) a.huge i r (dR_nonneg Q)
    (by omega)
  exact relaxed_errors a.huge a.dim (m.adjusted a).sym (reversible_sym _) s x z a.small i f
    (by omega)

end Front
end BGT.Gap.Power.Rotations
