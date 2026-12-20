/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalProbes

/-! Two-stage covering of an almost metabelian family by recording commutators, then one vector per rigid part. -/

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
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

variable [DecidableEq (Rot E)] {D : Finset (Rot E)} [Finite I]

omit [Finite I] in
theorem ProbeCost.shrink (pr : ProbeCost E m j ε δ)
    (one : 1 ∈ D) (h : s.Nonempty)
    (cut : ∀ W ∈ D^m, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,W⁆) ε)
    (pos : 0 < N) :
    ∃ b, Shrink s b (N^j) ∧
      ∀ i ∈ b, ∀ k ∈ b, ∀ W ∈ D, ce W ((R i)⁻¹*R k) ≤ δ := by
  obtain ⟨P,d,count,test⟩ := pr D one
  obtain ⟨b,u,r⟩ := shrink_many (t := P) h (fun W i => ⁅R i,W⁆)
    (fun W w => cut W (d w))
  exact ⟨b,⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos count))⟩,
    fun _ hi _ hk => test.differences r hi hk⟩

theorem ProbeCost.meta (pr : ProbeCost E m j ε δ) (one : 1 ∈ D) (h : s.Nonempty)
    (mem : ∀ i ∈ s, R i ∈ D)
    (small : ∀ W ∈ D^m, ∀ i ∈ s, ∀ k ∈ s, ce ⁅R i,W⁆ ⁅R k,W⁆ ≤ η)
    (first : AbelCost E η ε N) (second : AbelCost E (δ+δ) ρ M) (pos : 0 < N) :
    ∃ b, Shrink s b (N^j*M) ∧ Tight b R ρ := by
  have c (W) (w : W ∈ D^m) (v) (sub : v ⊆ s) (ne : v.Nonempty) :
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,W⁆) ε := by
    apply first ne
    intro i hi k hk
    exact (ce.op_eq _ _).symm.trans_le (small W w i (sub hi) k (sub hk))
  obtain ⟨b,u,r⟩ := pr.shrink one h c pos
  obtain ⟨i,hi⟩ := u.2.1
  have comm : NearComm b (fun j => (R i)⁻¹*R j) (δ+δ) := by
    intro x hx y hy
    rw [← ce.op_eq]
    refine (ce.mul _ _ _).trans (add_le_add ?_ ?_)
    · rw [ce.inv]
      exact r i hi y hy _ (mem _ (u.1 hi))
    exact r i hi y hy _ (mem _ (u.1 hx))
  obtain ⟨a,sh,tight⟩ := second u.2.1 comm
  exact ⟨a,u.trans sh,tight.shift⟩

end Sketch
end BGT.Gap.Power.Rotations
