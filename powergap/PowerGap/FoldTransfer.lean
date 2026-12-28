/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldLedger
public import PowerGap.FoldRefine

/-! The displacement conclusion from a refinement property and a local record. Adapted from LocalTransfer. -/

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

theorem window_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^14900000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (localize : Window C (2^(t^8)) ρ σ N)
    (np : 1 ≤ N) (room : 2*invPower n 5 ≤ ρ) (strong : σ ≤ invPower n 120)
    (gap : Improves C (motionTest P b) (fun i => 16^i) (t^2) A (invPower n 116) η)
    (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      s.card ≤ (T.card*N)^(t^4)*A^(t^2)*2^(t^15*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  let D := Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹
  have inside : D ⊆ C^(2^(t^8)) := filter_subset _ _
  have d : 1 ∈ D := mem_filter.mpr ⟨one_mem_pow one,act.zero (by positivity)⟩
  obtain ⟨T,u,w,y⟩ := ud.net D (invPower_pos large 5).le
  obtain ⟨U,a,_⟩ := y _ d
  have pos := card_pos.mpr (show T.Nonempty from ⟨U,a⟩)
  have pr : 1 ≤ (n^6130)^(t^4) := Nat.one_le_pow _ _ (by positivity)
  refine ⟨T,u,w,?_⟩
  refine costly_budget big lo hi dim sm gap
    (act.decay (b := b) sub) (fun _ _ => act.zero (by positivity)) (fun X x => ?_)
    ne eq (Nat.mul_pos pos np) ?_ sep
  · exact (first _ x).mono (by norm_num)
  intro i h W z v r g
  have mid : ∀ j ∈ v, ⁅(R i)⁻¹*R j,W⁆ ∈ D := by
    intro j e
    exact act.nearby sub one sym big (local_probe_size big hi) pr fine
      (show (R i)⁻¹*R j ∈ C from eq ▸ rel_pair h (r e)) z

  obtain ⟨b',c,ok⟩ := localize.mesh y room inside g mid
  exact ⟨b',c,fun x hx z hz => (ok x hx z hz).trans strong⟩

end ShortProbes
end BGT.Gap.Power.Rotations
