/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneAverage

/-! One atom works for a sizeable proportion of a fixed family. This step uses a first moment only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem atom_high {f : Rot E → ℝ} (h : ε ≤ law.mean f) :
    ∃ u ∈ law.atoms, ε ≤ f u.2 := by
  have a : law.mean (fun U => -1*f U) ≤ -ε := by
    rw [expect_scale]; linarith
  obtain ⟨u,v,w⟩ := atom_witness a
  exact ⟨u,v,by linarith⟩

theorem many_above {D : Type} {s : Finset D} {f : D → ℝ}
    (u : ∀ i ∈ s, f i ≤ 1) (p : 0 ≤ δ)
    (a : (s.card:ℝ)*ε ≤ ∑ i ∈ s, f i) :
    ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i := by
  classical
  refine ⟨s.filter (fun i => δ ≤ f i),filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h : ∑ i ∈ s, f i ≤ ∑ i ∈ s, ((if δ ≤ f i then (1:ℝ) else 0) + δ) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith only [p,u i hi]
    next lo => exact (le_of_not_ge lo).trans (by rw [zero_add])
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul] at h
  linarith only [a,h]

omit [FiniteDimensional ℝ E] in
theorem many_means {D : Type} {s : Finset D} {f : D → Rot E → ℝ}
    (p : 0 ≤ δ) (u : ∀ i ∈ s, ∀ V, f i V ≤ 1)
    (a : ∀ i ∈ s, ε ≤ law.mean (f i)) :
    ∃ x ∈ law.atoms, ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i x.2 := by
  have e : (s.card:ℝ)*ε ≤ law.mean (fun V => ∑ i ∈ s, f i V) := by
    rw [expect_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum a
  obtain ⟨x,v,h⟩ := atom_high e
  exact ⟨x,v,many_above (fun i hi => u i hi x.2) p h⟩

variable [DecidableEq (Rot E)]

omit [Finite I] in
theorem PlaneTest.many_parts (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : ∀ V ∈ a, invPower t 6425 ≤ tau (op V)) :
    ∃ U ∈ (relatives s₀ R)^(2*q), ∃ b ⊆ a, (a.card:ℝ)*(invPower t 6425/4) ≤ b.card ∧
      ∀ V ∈ b, invPower t 6425/2 ≤ partTrace L (turn V U⁻¹) := by
  have n := invPower_pos big 6425
  obtain ⟨x,u,b,sub,c,e⟩ := many_means (s := a) (f := fun V U => partTrace L (turn V U⁻¹))
    (law := law) (show 0 ≤ invPower t 6425/2 by positivity)
    (fun _ _ _ => (le_abs_self _).trans (partTrace_bound _ _))
    (fun V hv => d.part L big dim (v V hv))
  rw [show 3*invPower t 6425/4-invPower t 6425/2 = invPower t 6425/4 by ring] at c
  exact ⟨x.2,d.short _ u,b,sub,c,e⟩

end Sketch
end BGT.Gap.Power.Rotations
