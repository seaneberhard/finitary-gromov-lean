/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldFine

/-! Displacement from an arbitrary fine cover. No separation of centres is assumed. -/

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

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
variable {t A N : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000
variable {n B g q w v h : ℕ}

variable {centers : Finset (E →L[ℝ] E)}

def windowCost (d t N g m h : ℕ) := (N^(g*m)*2^(t^12*d))^h

theorem displacement (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n) (fineK : k+t^7 ≤ 2^(t^2))
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t)
    (clock : 2^h = t^10) (wp : 1 ≤ w) (wn : w ≤ n)
    (cover : ∀ U ∈ C^(2^(t^16*w)), ∃ Z ∈ centers, ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*w))⁻¹)
    (size : centers.card ≤ N^w) (np : 1 ≤ N) (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 300 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 300) ∧
      let Z := windowCost (finrank ℝ E) t N g m h
      s.card ≤ (T.card*Z)^(t^4)*(Z^(g*m))^(t^2)*2^(t^15*finrank ℝ E) := by
  have tn : t ≤ n := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans lo
  have nn := big.trans tn
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  let Z := windowCost (finrank ℝ E) t N g m h
  have z : 0 < Z := by unfold Z windowCost; positivity
  refine carry act sub big lo hi dim fineK ks slots width gain kn words enough ?_ z first ne eq sep
  intro I inst a Y an xs tight
  have j : 4*n^(12*(100*2^h)) ≤ 2^(t^12) := by rw [clock]; exact clock_j big hi
  have prec : √(finrank ℝ E:ℝ)*(2*((2:ℝ)^(t^16*w))⁻¹) <
      invPower n (100*2^h) ^ penalty g w := by
    rw [clock]
    exact clock_fine big nn hi dim steps wp
  obtain ⟨b',c,ok⟩ := local_record nn dim (le_refl 100) ks slots width gain kn words j
    enough (steps.trans tn) wn one sym xs (price_length big hi words steps wp)
    prec cover size np wp an tight
  rw [clock] at ok
  exact ⟨b',c,fun x hx y hy => (ok x hx y hy).trans (deep_reached big nn steps)⟩

end ShortProbes
end BGT.Gap.Power.Rotations
