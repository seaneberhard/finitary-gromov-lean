/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelControl
public import PowerGap.PlaneActive

/-! A common contraction almost commuting with all generators and fixed on the left by all the near identities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem ArcControl.active (g : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      (∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  obtain ⟨T,H,k,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  let F := S.filter (fun V => NearOn V 1 (r+r) (3*η))
  have t : Active F D m δ A := by
    intro i hi U u W v
    obtain ⟨q,e⟩ := mem_filter.mp v
    have x := h (U⁻¹*W*U) (mem_filter.mpr ⟨conjugates i hi U u W q,e.pull U⟩)
    rw [← op_left U] at x
    rw [← mul_assoc,mul_sub,mul_one,← map_mul,← mul_assoc,
      mul_inv_cancel_left,map_mul] at x
    rwa [sub_mul,one_mul]
  obtain ⟨B,x,y,w,q⟩ := t.smooth z.tol many f a
  exact ⟨B,x,y,fun V v hn => w V (mem_filter.mpr ⟨v,hn⟩),q⟩

end Sketch
end BGT.Gap.Power.Rotations
