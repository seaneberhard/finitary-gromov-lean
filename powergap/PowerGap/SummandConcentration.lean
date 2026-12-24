/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandReturn
public import PowerGap.GraphCluster
public import PowerGap.ProbeBudget

/-! Apply the anchored row estimate at the original dimension. A concentrated set has at most one point per phase label. -/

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


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.concentration
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^1512396 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L)
    (sub : A₀ ⊆ D) (ne : A₀.Nonempty) (hi : invPower t (ℓ+3) ≤ meanScore A₀)
    (uniq : ∀ U ∈ A₀, ∀ V ∈ A₀, NearOn (U⁻¹*V) 1 (r+r) (3*((2:ℝ)^l)⁻¹) → U = V) :
    A₀.card ≤ 2^(20*finrank ℝ E+(l+3)*2) := by
  obtain ⟨F,sf,⟨X,x⟩,count,near⟩ := concentrated_rows fit big rank p.arc.scalar ne hi one
    (fun U u V v => mem U (sub u) V (sub v)) ctr bad
  let f := fun Y : F => X⁻¹*Y.val
  have c (Y : F) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ (sub (sf x)) _ (sub (sf Y.property))
  have h (Y : F) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    close_high J ((near X x Y.val Y.property).trans (by linarith only [invPower_one big 100]))
  obtain ⟨g,num,eq⟩ := p.arc.labels c h
  have inj : Set.InjOn g (univ : Finset F) := by
    intro Y hy W hw e
    have n := eq Y hy W hw e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    exact Subtype.ext (uniq _ (sf Y.property) _ (sf W.property) n)
  rw [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num
  rw [pow_add]
  exact count.trans (Nat.mul_le_mul_left _ num)

end Sketch
end BGT.Gap.Power.Rotations
