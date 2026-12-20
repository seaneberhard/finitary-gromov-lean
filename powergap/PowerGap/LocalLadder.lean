/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalDescent

/-! Paying for each descent once. All successive relative alphabets are contained in the original one. -/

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
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I]

theorem ProbeCost.descent (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k < h, f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) h) δ)
    (hi : n ≤ h) : ∃ b, Shrink s b ((M^j)^n) ∧
      Centered (relatives b R) (localLevel f a₀ (relatives b R) (h-n)) δ := by
  induction n with
  | zero =>
    rw [Nat.sub_zero,pow_zero]
    exact ⟨s,⟨Subset.rfl,ne,by simp⟩,old⟩
  | succ n ih =>
    obtain ⟨b,z,prev⟩ := ih (by omega)
    have i : h-(n+1) < h := by omega
    rw [show h-n = h-(n+1)+1 by omega] at prev
    obtain ⟨a,c,t⟩ := pr.down mc mp pos len fit gap sh i (w _ i) (next _ i) (unit _ i)
      z.2.1 ((rel_sub z.1).trans d) prev
    rw [pow_succ]
    exact ⟨a,z.trans c,t⟩

theorem Centered.last (ne : s.Nonempty)
    (center : Centered (relatives s R) (relatives s R) δ)
    (pay : AbelCost E δ ρ N) : ∃ b, Shrink s b N ∧ Tight b R ρ := by
  have a := ne
  obtain ⟨i,hi⟩ := a
  have c : NearComm s (fun k => (R i)⁻¹*R k) δ :=
    fun k hk t ht => (ce.op_eq _ _).symm.trans_le (center _ (rel_pair hi hk) _ (rel_pair hi ht))
  obtain ⟨b,q,h⟩ := pay ne c
  exact ⟨b,q,h.shift⟩

end Sketch
end BGT.Gap.Power.Rotations
