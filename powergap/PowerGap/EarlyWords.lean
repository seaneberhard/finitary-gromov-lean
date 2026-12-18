/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResonanceKill
public import PowerGap.CommutatorStep

/-! Absence of the two useful kinds of short word forces a gap in the scalar trace, stable under powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {D D' : Finset (Rot E)} {θ x a : ℝ} {q r m L Q : ℕ}

structure Early (D : Finset (Rot E)) (J : E →L[ℝ] E) (ε θ : ℝ) : Prop where
  upper : ∀ V ∈ D, 1/100 < bias J V → 1-bias J V ≤ ε^2
  lower : ∀ V ∈ D, TwoTraces J V → bias J V ≤ θ

theorem Early.subset (b : Early D J ε θ) (l : D' ⊆ D) : Early D' J ε θ :=
  ⟨fun V hv => b.upper V (l hv),fun V hv => b.lower V (l hv)⟩

theorem Early.low (b : Early D J ε θ) (v : V ∈ D)
    (l : bias J V ≤ 1/100) (h : bias J (V^2) ≤ 1/100) : bias J V ≤ θ := by
  refine b.lower _ v ⟨l.trans (by norm_num),?_⟩
  rw [bias,map_pow] at h
  exact h.trans (by norm_num)

theorem Early.square (b : Early D J ε θ) (v : V^2 ∈ D) (ex : ε^2 ≤ x^2/4) :
    bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ x^2/4 := by
  rw [sq] at v
  exact or_iff_not_imp_left.mpr (fun h => (b.upper _ v (lt_of_not_ge h)).trans ex)

variable [Nontrivial E]

theorem bias_step (s : ScalarList J K) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (a : 1-bias J U ≤ ε^2) (b : 1-bias J V ≤ ε^2) : 1/100 < bias J (U*V) := by
  have h := near_multiplicative s nn a V
  rw [norm_sub_rev] at h
  have g := (norm_sub_norm_le _ _).trans h
  rw [norm_mul] at g
  change bias J U*bias J V-bias J (U*V) ≤ _ at g
  have d : 9/10 ≤ bias J U := by nlinarith only [nn,tiny,a]
  have e : 9/10 ≤ bias J V := by nlinarith only [nn,tiny,b]
  linarith only [mul_le_mul d e (by norm_num) (by unfold bias; positivity),tiny,g]

theorem Early.flat (b : Early D J ε θ) (s : ScalarList J K)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (p : 0 < H)
    (mem : ∀ i ≤ H, V^i ∈ D) (hi : 1/100 < bias J V) : FlatPowers J V H ε := by
  have d := b.upper V (by simpa using mem 1 p) hi
  intro i le
  induction i with
  | zero =>
    simp [bias,ctau_one (scalar_skew (scalar_cases s).1),sq_nonneg]
  | succ i ih =>
    refine b.upper _ (mem _ le) ?_
    rw [pow_succ]
    exact bias_step s nn tiny (ih (by omega)) d

end Sketch
end BGT.Gap.Power.Rotations
