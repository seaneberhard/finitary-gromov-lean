/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SuffixSum

/-! For any number of disjoint classes the cost of transposition is paid only once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

variable [DecidableEq X] {G : X → Finset I}

omit [Fintype X] [Fintype I] in
theorem class_away (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (a : X) (l : List X)
    (fresh : a ∉ l) : Disjoint (G a) (l.toFinset.biUnion G) := by
  apply disjoint_left.mpr
  intro i p q
  obtain ⟨b,h,r⟩ := mem_biUnion.mp q
  exact disjoint_left.mp (dis a b (fun e => fresh (e.symm ▸ (List.mem_toFinset.mp h)))) p r

omit [Fintype X] in
theorem suffix_disjoint (v : (I → D) → E)
    (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (l : List X) (nd : l.Nodup) :
    SuffixBound (l.toFinset.biUnion G) ((l.map (fun i => singlePart v (G i))).prod)
      (stepSize v ^ l.length * (finrank ℝ E:ℝ)) := by
  induction l with
  | nil => simpa using (SuffixBound.one (I := I) (D := D) (E := E))
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    have eu : (a::l).toFinset.biUnion G = G a ∪ l.toFinset.biUnion G := by
      ext i
      simp
    rw [eu,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ',mul_assoc]
    exact (ih n).add (by unfold stepSize; positivity) v (class_away dis a l h)

omit [Fintype X] in
theorem disjoint_product (v : (I → D) → E)
    (dis : ∀ a b, a ≠ b → Disjoint (G a) (G b)) (a : X) (l : List X) (nd : (a::l).Nodup) :
    ‖singlePart v (G a) * ((l.map (fun i => singlePart v (G i))).prod)‖ ≤
      stepSize v ^ (l.length + 1)*(finrank ℝ E:ℝ) := by
  obtain ⟨h,n⟩ := List.nodup_cons.mp nd
  rw [pow_succ',mul_assoc]
  exact (suffix_disjoint v dis l n).last (by unfold stepSize; positivity) v
    (class_away dis a l h)

end Sketch
end BGT.Gap.Power.Rotations
