/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianGram
public import PowerGap.VolumeCost

/-! One unit vector detects all the operator distances in a rigid almost commuting family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {I : Type} {s : Finset I} {Y : I → Rot E} {σ : ℝ}

def NearComm (s : Finset I) (Y : I → Rot E) (ε : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, commError (op (Y i)) (Y j) ≤ ε

theorem rigid_distance (hard : Rigid s (fun i => op (Y i)) 1 τ)
    (d : 2 ≤ finrank ℝ E) (c : NearComm s Y ε) (pg : 0 < g)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*(8*ε)) ≤ τ)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ θ : ℝ, ‖adjoint (op (Y i)-op (Y j))*(op (Y i)-op (Y j))-θ • 1‖ ≤
      (finrank ℝ E:ℝ)*g := by
  let D := op (Y i)-op (Y j)
  have symm : (adjoint D*D).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adjoint D (D x),y⟫ = ⟪x,adjoint D (D y)⟫
    rw [adjoint_inner_left,adjoint_inner_right]
  obtain ⟨θ,Q,_,w,h,e⟩ := hard.median (by decide) (by omega) symm
    (fun k hk => difference_gram_comm (c i hi k hk) (c j hj k hk)) pg fit
  have z := Q.finrank_add_finrank_orthogonal
  have u := hard Q (fun k hk => (h k hk).trans fit)
  have f : Q = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have v : Qᗮ.starProjection = 1 := by
    rw [f]
    simp only [Submodule.bot_orthogonal_eq_top]
    ext x
    exact starProjection_eq_self_iff.mpr (by trivial)
  rw [v,one_mul] at e
  exact ⟨θ,e⟩

end Sketch
end BGT.Gap.Power.Rotations
