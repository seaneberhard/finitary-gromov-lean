/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Rayleigh

/-! Keep the commutator estimate supplied by the cut, also for tests outside the original family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I D : Type} [Fintype D] {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {g θ ε τ : ℝ} {s : Finset I} {U : I → (E →L[ℝ] E)} {r : ℕ}

theorem Below.precise (q : Below S Q θ) (rank : finrank ℝ Q + r ≤ finrank ℝ E)
    (hard : Rigid s U r τ)
    (symm : S.toLinearMap.IsSymmetric)
    (moves : ∀ x ∈ s, ‖S * U x - U x * S‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ) :
    ∃ R : Submodule ℝ E, finrank ℝ R ≤ r ∧ Below S R (θ+(finrank ℝ E:ℝ)*g) ∧
      ∀ X : E →L[ℝ] E, ‖R.starProjection*X-X*R.starProjection‖ ≤
        (finrank ℝ E:ℝ)^2*(g⁻¹*‖S*X-X*S‖) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  have gap' := hard.cut d moves sep gp (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at gap' bound
  refine ⟨axis b u,?_,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  rw [axis_rank] at small ⊢
  · omega
  intro X
  have a := d.cut (X := X) sep gp le_rfl
  rwa [Fintype.card_fin] at a

end Sketch
end BGT.Gap.Power.Rotations
