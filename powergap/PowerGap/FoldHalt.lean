/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldCombined

/-! The last cell on all the moving summands. -/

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
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B w y u g Base W₀ : ℕ} {centers : Finset (E →L[ℝ] E)}

variable {β L : ℕ} {ν : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] [∀ i, FiniteDimensional ℝ (F' i)] in
theorem halt (sub : ∀ X ∈ C, X ∈ H)
    (faithful : ∀ U ∈ H, Motion P (b ∪ c) U (((2:ℝ)^k)⁻¹) → ud U 1 ≤ ((2:ℝ)^k)⁻¹)
    (precision : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ ν)
    (shift : MoveAt C P l t k ν β)
    (hold : ∀ X ∈ C^l, Motion P b X (1/2000))
    (inside : T ⊆ C^l) (sep : UDSeparated T ν)
    (cv : ∀ i ∈ c, Shadow P i T (1/2000) (2^N)) :
    T.card ≤ 2^(N*c.card+β) := by
  by_cases nt : T.Nonempty
  · obtain ⟨A,⟨a,ne,pay⟩,tight⟩ := cluster_many nt cv
    have al : A ⊆ C^l := a.trans inside
    have fits : Cluster P (b ∪ c) A (1/2000+1/2000) := by
      intro i v X x Y y
      rcases mem_union.mp v with w | w
      · exact (ud.tri _ 1 _).trans (add_le_add (hold _ (al x) i w)
          ((ud.symm _ _).le.trans (hold _ (al y) i w)))
      exact tight _ w _ x _ y
    obtain ⟨D,d,dist,s⟩ := shift le_rfl ne al (fun U u V v => sep U (a u) V (a v)) fits
    have zd : ∀ U ∈ D, ud U 1 ≤ ((2:ℝ)^k)⁻¹ := by
      intro U u
      obtain ⟨i,w⟩ := mem_filter.mp (d u)
      exact faithful U (closed_word sub i) w
    have z : D.card ≤ 1 := Finset.card_le_one.mpr (by
      intro U x V y
      by_contra e
      exact (dist U x V y e).not_ge (((ud.tri _ 1 _).trans
        (add_le_add (zd U x) ((ud.symm _ _).le.trans (zd V y)))).trans precision))
    have last := s.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z (t^4)))
    rw [one_pow,one_mul] at last
    rw [pow_add,pow_mul]
    exact pay.trans (Nat.mul_le_mul_left _ last)
  rw [not_nonempty_iff_eq_empty.mp nt]
  simp

end ShortProbes
end BGT.Gap.Power.Rotations
