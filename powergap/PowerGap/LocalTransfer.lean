/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBlockLast
public import PowerGap.LocalRefine
public import PowerGap.LocalSum

/-! Transfer a coarse record on all marked summands to an exponential displacement constraint. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

theorem Actions.transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^14350000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C (2^(t^8)+2^(t^8)) (invPower n 5) η)
    (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      s.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  let D := Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹
  have inside : D ⊆ C^(2^(t^8)) := filter_subset _ _
  have d : 1 ∈ D := mem_filter.mpr ⟨one_mem_pow one,act.zero (by positivity)⟩
  obtain ⟨T,u,w,y⟩ := ud.net D (invPower_pos large 5).le
  obtain ⟨U,a,_⟩ := y _ d
  have pos := card_pos.mpr (show T.Nonempty from ⟨U,a⟩)
  have f := final_cost big large hi sm
  have ac : AbelCost E η (invPower n 120) (2^(t^4*finrank ℝ E)) :=
    abel_cost_bound (k := 120) large dim f.1 f.2
  have pr : 1 ≤ (n^6130)^(t^4) := Nat.one_le_pow _ _ (by positivity)
  refine ⟨T,u,w,le_trans ?_ (final_sum big _ _)⟩
  refine local_budget big lo hi dim sm (gap.weaken one (invPower_mono large (by decide)))
    (act.decay (b := b) sub) (fun _ _ => act.zero (by positivity)) (fun X x => ?_)
    ne eq (by positivity) ?_ sep
  · exact (first _ x).mono (by norm_num)
  intro i h W z v r g
  refine gap.refine sym ac inside u y g ?_
  intro j e
  exact act.nearby sub one sym big (local_probe_size big hi) pr fine
    (show (R i)⁻¹*R j ∈ C from eq ▸ rel_pair h (r e)) z

end Sketch
end BGT.Gap.Power.Rotations
