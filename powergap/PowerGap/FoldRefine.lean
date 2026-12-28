/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldWindow

/-! Pay for the stronger conclusion on a nested local level. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] {B A t : ℕ}

variable {H L : ℕ} {τ : ℕ → ℕ} {α : ℝ}

theorem Window.improves (localize : Window C l ρ σ N)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (unit : ∀ i ≤ h, f i 1)
    (len : ∀ i ≤ h, 4*(a₀ i*m^H+1) ≤ l) (near : ((m^H:ℕ):ℝ)*δ ≤ ρ)
    (sch : ∀ i ≤ h, Schedule n B H k m τ α (a₀ i*σ) σ)
    (dim : finrank ℝ E ≤ n) (rp : 0 ≤ α) (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (room : 2*((B^H:ℕ):ℝ)*α + 2*((2:ℝ)^j)⁻¹ ≤ η/2)
    (np : 1 ≤ N) : Improves C f a₀ h (N^(H*m)) δ η := by
  intro i u I inst s R ne d weak
  let D := localLevel f a₀ (relatives s R) i
  have sub : D ⊆ (relatives s R)^(a₀ i) := filter_subset _ _
  have e : 1 ∈ D := level_one (rel_one ne) (unit _ u)
  have test := localize.tests one sym (len _ u) near d sub weak
  obtain ⟨b,c,good⟩ := adaptive (sch _ u) dim e rp enough room ne np test
  refine ⟨b,c,?_⟩
  intro V v U w
  rw [ce.symm]
  exact good U w V (level_mono (rel_sub c.1) v) (mem_filter.mp v).1

end ShortProbes
end BGT.Gap.Power.Rotations
