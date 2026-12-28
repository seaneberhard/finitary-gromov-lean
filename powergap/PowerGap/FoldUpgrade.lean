/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldRecord
public import PowerGap.LocalTransfer

/-! A version of the descent that pays for accuracy on each level.
It does not require separated centres in the long product cover.
Adapted from the project's LocalDescent and LocalLadder. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] {B A t : ℕ}

def Improves (C : Finset (Rot E)) (f : ℕ → Rot E → Prop) (a₀ : ℕ → ℕ) (h A : ℕ)
    (δ η : ℝ) : Prop :=
  ∀ i ≤ h, ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E},
    s.Nonempty → relatives s R ⊆ C →
    Centered (relatives s R) (localLevel f a₀ (relatives s R) i) δ →
    ∃ b, Shrink s b A ∧ Centered (relatives b R) (localLevel f a₀ (relatives b R) i) (η/2)

theorem costly_down (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : Improves C f a₀ h A δ η)
    (sh : OrbitDecay C f r h) (i : k < h) (w : a₀ k+2 ≤ r)
    (next : 4*(a₀ k+2) ≤ a₀ (k+1)) (id : f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) (k+1)) δ) :
    ∃ b, Shrink s b (A*M^j) ∧ Centered (relatives b R) (localLevel f a₀ (relatives b R) k) δ := by
  obtain ⟨v,hv,best⟩ := gap (k+1) i ne d old
  have subd := (rel_sub hv.1).trans d
  have sym := relatives_inv v R
  have one := rel_one (R := R) hv.2.1
  have sub := level_orbit (f := f) sym one w
  have small (X) (x : X ∈ orbitLetters (relatives v R) (localLevel f a₀ (relatives v R) k))
      (Y) (y : Y ∈ orbitLetters (relatives v R) (localLevel f a₀ (relatives v R) k))
      (W) (u : W ∈ relatives v R) (Z) (_ : Z ∈ (relatives v R)^l) :
      ce ⁅⁅X,Y⁆,W⁆ Z ≤ η := by
    have a := best _ (sh.step subd sym one i (by omega) next x y) _ u
    have b := ce_close ⁅⁅X,Y⁆,W⁆ 1 Z
    rw [ce_one, ce.comm] at b
    linarith only [a,b]
  obtain ⟨b,c,g⟩ := pr.pass mc mp pos (level_one one id) hv.2.1 rfl sub fit small
  exact ⟨b,hv.trans c,g.sub (level_mono (rel_sub c.1))⟩

theorem costly_descent (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : Improves C f a₀ h A δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k < h, f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) h) δ)
    (hi : n ≤ h) : ∃ b, Shrink s b ((A*M^j)^n) ∧
      Centered (relatives b R) (localLevel f a₀ (relatives b R) (h-n)) δ := by
  induction n with
  | zero =>
    rw [Nat.sub_zero,pow_zero]
    exact ⟨s,⟨Subset.rfl,ne,by simp⟩,old⟩
  | succ n ih =>
    obtain ⟨b,z,prev⟩ := ih (by omega)
    have i : h-(n+1) < h := by omega
    rw [show h-n = h-(n+1)+1 by omega] at prev
    obtain ⟨a,c,t⟩ := costly_down pr mc mp pos fit gap sh i (w _ i) (next _ i) (unit _ i)
      z.2.1 ((rel_sub z.1).trans d) prev
    rw [pow_succ]
    exact ⟨a,z.trans c,t⟩

end ShortProbes
end BGT.Gap.Power.Rotations
