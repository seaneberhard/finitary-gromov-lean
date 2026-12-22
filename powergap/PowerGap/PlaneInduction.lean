/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneRestrictions
public import PowerGap.SparsePlane
public import PowerGap.LocalChunkInduction

/-! Applying the smaller-parameter hypothesis on a common plane, with a return map for the resulting cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)] [Nontrivial P]
variable {I : Type} {F' : I → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq I]
  {H₀ : Subgroup (Rot P)} {R : ∀ i, Rot P → Rot (F' i)} {c : Finset I}
  {C₀ : Finset (Rot P)} {Q₀ T₀ e i t : ℕ} {σ : ℝ}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.induct
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^851900)))
    (act : Actions H₀ R) (sub : ∀ X ∈ C₀, X ∈ H₀)
    (lift : ∀ X ∈ (addInverses C₀)^(2^(t^851900)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i)) (dim : finrank ℝ E ≤ t^3000001)
    (precision : wordEps (t^851900) ≤ wordEps (101*t^851700))
    (price : (l+3)*2 ≤ t^(e+J₁-i))
    (b₁ : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000)
    (ok : wordEps (t^851900) ≤ invPower (t^3000001) 5)
    (cheap : (l+3)*2+8 ≤ t^3000004)
    (sep : UDSeparated C₀ (invPower (t^3000001) 5))
    (many : 2^(t^(e+J₁-i)) ≤ C₀.card)
    (norm : ∀ j ∈ c, ∀ U ∈ H₀, ∀ V ∈ H₀, ud (R j U) (R j V) ≤ ud U V)
    (dims : ∀ j ∈ c, finrank ℝ (F' j) ≤ 2*t^(e-h₁))
    (blocks : c.card ≤ t^(h₁+4-i)) :
    ∃ A : Finset (Rot P), (∀ X ∈ A, X ∈ H₀) ∧
      (∀ X ∈ A, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) ∧
      UDSeparated A (invPower (t^3000001) 5) ∧
      Cluster R c A (1/2000+1/2000) ∧ 2^(t^3000004) < A.card := by
  obtain ⟨one,sym,incl⟩ := addInverses_properties C₀
  obtain ⟨gap,pay⟩ := p.restrictions lift precision price
  have h := addInverses_inside sub
  obtain ⟨A,z,y⟩ := chunk_induction act h one sym big size fund
    (P.finrank_le.trans dim) gap pay (p.sparse b₁ sm ok lift cheap) incl sep many norm dims blocks
  exact ⟨A,fun X x => closed_word h (z x),fun X x => lift _ (z x),y⟩

end Sketch
end BGT.Gap.Power.Rotations
