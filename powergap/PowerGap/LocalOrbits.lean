/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalAlphabets

/-! Conjugacy orbits of probes under a centrality hypothesis on letter commutators. -/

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

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

def MetaCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (Rot E)] (m : ℕ) (η ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E} {D : Finset (Rot E)},
    1 ∈ D → s.Nonempty → (∀ i ∈ s, R i ∈ D) →
    (∀ W ∈ D^m, ∀ i ∈ s, ∀ k ∈ s, ce ⁅R i,W⁆ ⁅R k,W⁆ ≤ η) →
    ∃ b, Shrink s b N ∧ Tight b R ρ

theorem ProbeCost.to_meta (pr : ProbeCost E m j ε δ)
    (first : AbelCost E η ε N) (second : AbelCost E (δ+δ) ρ M) (pos : 0 < N) :
    MetaCost E m η ρ (N^j*M) := by
  intro I _ s R D one h mem small
  exact pr.meta one h mem small first second pos

def metaErr (r n : ℕ) (η : ℝ) : ℝ := (n:ℝ)*((n:ℝ)*(2*((↑(5*(r*n):ℕ):ℝ)*η)))

theorem MetaCost.orbits [Finite I] (mc : MetaCost E m (metaErr r (p*m) η) ρ M)
    (mp : 1 ≤ m) (sym : D⁻¹ = D) (one : 1 ∈ D)
    (e : 1 ∈ K) (h : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) (x : X ∈ K^p)
    (sub : orbitLetters D K ⊆ D^r) (fit : 25*(r*(p*m))+8*r ≤ l)
    (small : ∀ A ∈ orbitLetters D K, ∀ B ∈ orbitLetters D K, ∀ W ∈ D,
      ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ∃ b, Shrink s b M ∧ Tight b (fun i => R i*X*(R i)⁻¹) ρ := by
  have o := orbit_one one e
  refine mc (D := orbitLetters D K ^ p) (one_mem_pow o) h
    (fun i hi => orbit_word (mem i hi) x) ?_
  intro Y y i hi k hk
  rw [← pow_mul] at y
  have le : p ≤ p*m := Nat.le_mul_of_pos_right _ mp
  exact ce.meta sym one o sub (pow_subset_pow_right o le (orbit_word (mem i hi) x))
    y (pow_subset_pow_right o le (orbit_word (mem k hk) x)) y fit small

end Sketch
end BGT.Gap.Power.Rotations
