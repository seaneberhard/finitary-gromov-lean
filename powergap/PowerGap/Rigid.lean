/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Spectrum

/-! A formulation of the spectral dichotomy independent of the covering bookkeeping. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D X : E →L[ℝ] E} {U : I → (E ≃ₗᵢ[ℝ] E)}
  {s u : Finset I} {b : I} {r w : ℕ} {ρ τ e g : ℝ}

def Rigid (s : Finset I) (A : I → (E →L[ℝ] E)) (r : ℕ) (τ : ℝ) : Prop :=
  ∀ P : Submodule ℝ E,
    (∀ x ∈ s, ‖P.starProjection * A x - A x * P.starProjection‖ ≤ τ) →
      finrank ℝ P < r ∨ finrank ℝ Pᗮ < r

theorem preserves_of_commutes {M : E ≃ₗᵢ[ℝ] E} {P : Submodule ℝ E}
    (h : ∀ x ∈ s, ‖P.starProjection * (op M.symm * op (U x)) -
      (op M.symm * op (U x)) * P.starProjection‖ ≤ τ) :
    Preserves s U M P τ := by
  intro x hx v
  have a := (ContinuousLinearMap.le_opNorm _ (v:E)).trans
    (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _))
  change ‖P.starProjection (M.symm (U x v)) - M.symm (U x (P.starProjection v))‖ ≤
    τ * ‖(v:E)‖ at a
  rw [starProjection_eq_self_iff.mpr v.prop,norm_sub_rev] at a
  exact a

theorem opposite (P : Submodule ℝ E) :
    Pᗮ.starProjection * X - X * Pᗮ.starProjection =
      X * P.starProjection - P.starProjection * X := by
  have eq : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rw [eq,sub_mul,mul_sub,one_mul,mul_one]
  abel

theorem NoSplitAfter.rigid [Finite I] (h : NoSplitAfter s U r w ρ τ)
    (sub : u ⊆ s) (keep : price s U ρ ≤ 2^w * price u U ρ) (base : b ∈ u) :
    Rigid u (fun x => op (U b).symm * op (U x)) r τ := by
  intro P hP
  by_contra! bad
  refine h u sub keep b base P bad.1 bad.2 (preserves_of_commutes hP)
    (preserves_of_commutes ?_)
  intro x hx
  rw [opposite,norm_sub_rev]
  exact hP x hx

variable [Fintype ι] {A : I → (E →L[ℝ] E)} {v : OrthonormalBasis ι ℝ E}
    {a : ι → ℝ} {z : Finset ι}

theorem Rigid.cut (hard : Rigid s A r τ) (d : Diagonal v D a)
    (h : ∀ i ∈ s, ‖D * A i - A i * D‖ ≤ e)
    (sep : Separated z a g) (p : 0 < g) (fit : (Fintype.card ι : ℝ)^2 * (g⁻¹ * e) ≤ τ) :
    z.card < r ∨ Fintype.card ι < z.card + r := by
  have t := hard (axis v z) fun i hi => (d.cut sep p (h i hi)).trans fit
  rw [axis_rank] at t
  have y := axis_compl_rank v z
  omega

end BGT.Gap.Power.Rotations
