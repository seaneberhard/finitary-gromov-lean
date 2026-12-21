/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SparseMean
public import PowerGap.ProbeCommutators
public import PowerGap.PlaneFine
public import PowerGap.ArcLabels

/-! Fine phase labels on the large plane imply the hereditary small-mean test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable [Nontrivial E] {P : Submodule ℝ E} [Nontrivial P]
  {J K : E →L[ℝ] E} {F G B₀ : Finset (Rot P)} {X₀ : Rot P} {ρ τ d : ℝ}

theorem PlaneBounds.row_count
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ F, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (sep : UDSeparated F d) (x : X₀ ∈ F) :
    (F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫).card ≤ 2^((l+3)*2) := by
  let a := F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫
  choose R w h using fun Y : a => lift Y.val (mem_filter.mp Y.property).1
  obtain ⟨V,v,g⟩ := lift _ x
  let f := fun Y : a => V⁻¹ * R Y
  have c (Y : a) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ v _ (w Y)
  have b (Y : a) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    high_lift g (h Y) p.price sm dim (mem_filter.mp Y.property).2
  obtain ⟨q,num,eq⟩ := p.arc.labels c b
  have inj : Function.Injective q := by
    intro Y Z e
    have n := eq Y (mem_univ _) Z (mem_univ _) e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    have a₁ := (p.aligned (w Y) (w Z) (h Y) (h Z) n).trans ok
    exact Subtype.ext (by_contra fun t => (sep _ (mem_filter.mp Y.property).1
      _ (mem_filter.mp Z.property).1 t).not_ge a₁)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at num
  exact num

variable [DecidableEq (Rot P)]

theorem PlaneBounds.sparse
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ B₀^n, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (cheap : (l+3)*2+8 ≤ m) :
    SparseWords B₀ n d (2^m) := by
  intro A a z B b count
  have large : 200*2^((l+3)*2) ≤ B.card := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) cheap).trans count)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  exact mean_by_rows B large (fun _ x =>
    p.row_count dim sm ok (fun _ i => lift _ (a (b i))) (fun _ i _ j => z _ (b i) _ (b j)) x)

end Sketch
end BGT.Gap.Power.Rotations
