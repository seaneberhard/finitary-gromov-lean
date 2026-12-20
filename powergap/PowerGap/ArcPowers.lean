/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcLabels

/-! Power differences factor into translated copies of a single aligned difference. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


omit [Nontrivial E] in
theorem phase_word (p : NearOn (U⁻¹*V) 1 r η)
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    (U^k)⁻¹ * V^k ∈ (C.filter (fun W => NearOn W 1 r η))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (filter _ C)]
    have a : (U^k)⁻¹*(U⁻¹*V)*U^k ∈ C.filter (fun W => NearOn W 1 r η) :=
      mem_filter.mpr ⟨s k (by omega),p.pull (U^k)⟩
    have b := mul_mem_mul a (ih (fun j hj => s _ (by omega)))
    rw [show ((U^k)⁻¹*(U⁻¹*V)*U^k)*((U^k)⁻¹*V^k) = (U^(k+1))⁻¹*V^(k+1) by
      rw [pow_succ' U,pow_succ' V];group] at b
    exact b

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem CoreBudget.long (z : CoreBudget E ε η δ H m r) (p : δ ≤ 1) :
    finrank ℝ E ≤ m := by
  have a : (finrank ℝ E:ℝ) ≤ m := by
    have v := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (pow_le_one₀ z.tol p (n := 2))
    linarith only [z.many,v,Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  exact_mod_cast a

theorem ArcControl.powers (g : ArcControl E C J K r η δ ρ)
    (small : δ ≤ 1) (km : k ≤ finrank ℝ E)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    separation (U^k) (V^k) ≤ ρ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  have lim := km.trans (z.long small)
  have e := ((p.subset (show B ⊆ C from filter_subset _ _)).words g.scalar b z.powers
    z.nn z.tiny z.few z.scale z.room z.dim w lim (phase_word a s)).2
  have nn := z.scale
  apply e.frame_close (by positivity) g.scale
  have le : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
    refine le_trans ?_ z.walk
    gcongr
  have h := g.fit
  unfold dR at *
  rw [Nat.cast_add] at h
  linarith only [le,h,Nat.cast_nonneg (α := ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (sq_nonneg (3*η))]

end Sketch
end BGT.Gap.Power.Rotations
