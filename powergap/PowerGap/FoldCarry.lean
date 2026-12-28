/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldTimetable

/-! Using the parameter choices in the displacement bound. -/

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

theorem carry (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n) (fineK : k+t^7 ≤ 2^(t^2))
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (localize : Window C (2^(t^8)) (invPower n 100) (fine (deep t) g) N)
    (np : 1 ≤ N) (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 300 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 300) ∧
      s.card ≤ (T.card*N)^(t^4)*(N^(g*m))^(t^2)*2^(t^15*finrank ℝ E) := by
  have tn : t ≤ n := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans lo
  have nn := big.trans tn
  have a : n ≤ n^60 := Nat.le_self_pow (by decide) _
  have high : n^60 ≤ (2^t)^14900000 := (Nat.pow_le_pow_left hi 60).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  have count : B^g ≤ n^6 :=
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right B ks).trans (by omega : B*q ≤ m)) g).trans words
  have u (i : ℕ) (_ : i ≤ t^2) : motionTest P b i 1 := act.zero (by positivity)
  have gap : Improves C (motionTest P b) (fun i => 16^i) (t^2) (N^(g*m))
      (invPower (n^60) 116) (((2:ℝ)^(t^8))⁻¹) :=
    localize.improves one sym u (fun i l => time_budget big hi words l) (prior_near nn words)
      (fun i l => deep_schedule big nn hi ks slots width gain kn words l) dim
      (by unfold base; positivity) enough (deep_room big hi count) np
  have size : invPower (n^60) 5 = invPower n 300 := inv_scaled _ _ _
  rw [← size] at sep ⊢
  exact window_transfer act sub big (lo.trans a) high (dim.trans a) le_rfl fineK
    localize np (base_near nn) (deep_strong big hi nn g) gap first ne eq sep

end ShortProbes
end BGT.Gap.Power.Rotations
