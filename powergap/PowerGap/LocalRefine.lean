/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNet
public import PowerGap.LocalQuadratic
public import PowerGap.LocalBudget

/-! A coarse cell containing near-central differences can be refined to polynomial accuracy at linear cost. -/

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

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {R : I → Rot E} {N M : ℕ}
  {D T : Finset (Rot E)}

theorem CentralGap.refine (gap : CentralGap C (l+l) δ η) (sym : C⁻¹ = C)
    (ac : AbelCost E η ρ N) (inside : D ⊆ C^l) (sub : T ⊆ D) (mesh : UDMesh D T δ)
    (ne : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) :
    ∃ b, Shrink s b (T.card*N) ∧ Tight b R ρ := by
  obtain ⟨b,h,U,u,f⟩ := large_record ne (p := fun i U => ud (R i) U ≤ δ)
    (fun i hi => mesh _ (mem i hi))
  have y (i) (hi : i ∈ b) : U⁻¹*R i ∈ C^(l+l) :=
    sym_word_mul (sym_word_inv sym (inside (sub u))) (inside (mem i (h.1 hi)))
  have a : NearComm b (fun i => U⁻¹*R i) η := by
    intro i hi k hk
    rw [← ce.op_eq]
    apply gap _ (y i hi) _ _ (y k hk)
    rw [ud.unit_rel,ud.symm]
    exact f i hi
  obtain ⟨z,p,q⟩ := ac h.2.1 a
  refine ⟨z,h.trans p,?_⟩
  intro i hi k hk
  exact (ud.left U⁻¹ _ _).symm.trans_le (q i hi k hk)

theorem CentralGap.weaken (gap : CentralGap C (l+l) δ η) (one : 1 ∈ C) (sm : ε ≤ δ) :
    CentralGap C l ε η := by
  have h : C^l ⊆ C^(l+l) := pow_subset_pow_right one (by omega)
  exact fun _ u a _ v => gap _ (h u) (a.trans sm) _ (h v)

end Sketch
end BGT.Gap.Power.Rotations
