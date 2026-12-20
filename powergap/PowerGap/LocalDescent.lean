/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalLevels

/-! One step of the descending induction with a fixed test for small commutators. -/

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

def CentralGap (C : Finset (Rot E)) (l : ℕ) (δ η : ℝ) : Prop :=
  ∀ W ∈ C^l, ud W 1 ≤ δ → ∀ Z ∈ C^l, ce W Z ≤ η

theorem CentralGap.upgrade (gap : CentralGap C l δ η) (sym : D⁻¹ = D) (one : 1 ∈ D)
    (d : D ⊆ C) (len : 8*r+2 ≤ l) (x : X ∈ D^r) (y : Y ∈ D^r)
    (w : W ∈ D) (small : ce ⁅X,Y⁆ W ≤ δ) : ∀ Z ∈ D^l, ce ⁅⁅X,Y⁆,W⁆ Z ≤ η := by
  have u := bracket_charge sym x y
  have v : W ∈ D^1 := by simpa
  have z : ⁅⁅X,Y⁆,W⁆ ∈ D^l := by
    rw [commutatorElement_def ⁅X,Y⁆ W]
    exact pow_subset_pow_right one (by omega : 4*r+1+4*r+1 ≤ l)
      (sym_word_mul (sym_word_mul (sym_word_mul u v) (sym_word_inv sym u)) (sym_word_inv sym v))
  exact fun _ a => gap _ (pow_subset_pow_left d z) ((ce.comm _ _).trans_le small) _
    (pow_subset_pow_left d a)

theorem ProbeCost.down [Finite I] (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (i : k < h) (w : a₀ k+2 ≤ r)
    (next : 4*(a₀ k+2) ≤ a₀ (k+1)) (id : f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) (k+1)) δ) :
    ∃ b, Shrink s b (M^j) ∧ Centered (relatives b R) (localLevel f a₀ (relatives b R) k) δ := by
  have sym := relatives_inv s R
  have one := rel_one (R := R) ne
  have sub := level_orbit (f := f) sym one w
  have small (X) (x : X ∈ orbitLetters (relatives s R) (localLevel f a₀ (relatives s R) k))
      (Y) (y : Y ∈ orbitLetters (relatives s R) (localLevel f a₀ (relatives s R) k))
      (W) (u : W ∈ relatives s R) :=
    gap.upgrade sym one d len (sub x) (sub y) u
      (old _ (sh.step d sym one i (by omega) next x y) _ u)
  obtain ⟨b,c,g⟩ := pr.pass mc mp pos (level_one one id) ne rfl sub fit small
  exact ⟨b,c,g.sub (level_mono (rel_sub c.1))⟩

end Sketch
end BGT.Gap.Power.Rotations
