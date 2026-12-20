/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBegin

/-! The localization inequality. Exponential precision on the deepest level is charged only to the initial probes. -/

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

variable [Finite I] {B : ℕ}

theorem ProbeCost.count (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k ≤ h, f k 1)
    (base : a₀ 0 = 1) (first : ∀ X ∈ C, f 0 X)
    (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f a₀ C h)^p, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) ε)
    (pay : AbelCost E δ ρ B)
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ρ < ud (R i) (R k)) :
    s.card ≤ N^j*(M^j)^h*B := by
  obtain ⟨a,small,old⟩ := pr.start ne eq np (unit _ le_rfl) cut
  obtain ⟨b,t,q⟩ := pr.descent mc mp pos len fit gap sh w next
    (fun i hi => unit i hi.le) small.2.1 ((rel_sub small.1).trans eq.subset) old le_rfl
  rw [Nat.sub_self] at q
  have p := small.trans t
  have sub : relatives b R ⊆ C := (rel_sub p.1).trans eq.subset
  have g : relatives b R ⊆ localLevel f a₀ (relatives b R) 0 := by
    intro U u
    exact mem_filter.mpr ⟨by rw [base,pow_one];exact u,first _ (sub u)⟩
  obtain ⟨z,v,hz⟩ := Centered.last t.2.1 (q.sub g) pay
  have last := p.trans v
  exact last.2.2.trans ((Nat.mul_le_mul_left _ (hz.single last.1 sep)).trans_eq (Nat.mul_one _))

end Sketch
end BGT.Gap.Power.Rotations
