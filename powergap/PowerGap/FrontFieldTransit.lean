/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNetShift

/-! Two field reflections send any vector on the good space to any vector of equal length. -/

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

omit [DecidableEq (Rot E)]


theorem good_transitive (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (g : x ∈ Qᗮ) (h : y ∈ Qᗮ) (eq : ‖x‖ = ‖y‖) :
    ∃ U, Admissible Q J K U ∧ U x = y := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have t : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have b := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  let z := ‖x‖ • u
  have k : z ∈ Qᗮ := Qᗮ.smul_mem _ (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d)
  have w : z ∈ Pᗮ := Pᗮ.smul_mem _ (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d)
  have n : ‖z‖ = ‖x‖ := by rw [show z = _ from rfl,norm_smul,e,mul_one,Real.norm_of_nonneg
    (norm_nonneg _)]
  have i := field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) w)
  have j := field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) w)
  have r (v : E) (q : v ∈ Qᗮ) : fieldLine J K v ≤ Qᗮ :=
    field_free s (by rwa [f])
  refine ⟨_,(field_sign s (field_sub (r _ k) (r _ h))).product
    (field_sign s (field_sub (r _ g) (r _ k))),?_⟩
  change negateOn _ (negateOn _ x) = y
  rw [field_swap s n.symm (perp_symmetry i),field_swap s (n.trans eq) j]

end Front
end BGT.Gap.Power.Rotations
