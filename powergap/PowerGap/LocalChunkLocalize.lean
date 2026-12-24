/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkCell
public import PowerGap.LocalTransfer

/-! Translate a separated cell to a new alphabet of short words acting almost trivially on the prescribed summands. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem CentralGap.words (gap : CentralGap C l δ η) (one : 1 ∈ C)
    (inside : S ⊆ C^m) (fit : m*r ≤ l) : CentralGap S r δ η := by
  have h : S^r ⊆ C^l := fun _ x => pow_subset_pow_right one fit (word_charge inside x)
  exact fun _ x a _ y => gap _ (h x) a _ (h y)

theorem cluster_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^14900000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (tight : Cluster P b S (1/2000+1/2000)) :
    ∃ T ⊆ nearby P b C ((m+m)*2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      S.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  let R : S → Rot E := fun U => U.1
  let D := relatives S.attach R
  have a : D ⊆ C^(m+m) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact sym_word_mul (sym_word_inv sym (inside x.2)) (inside y.2)
  have w : ∀ X ∈ D, Motion P b X (1/4) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact (tight.motion act (fun _ z => closed_word sub (inside z)) x.2 y.2).mono (by norm_num)
  obtain ⟨T,d,g,p⟩ := act.transfer (fun _ z => closed_word sub (a z)) big lo hi dim sm fine
    (gap.words one a time) w (attach_nonempty_iff.mpr ne) (R := R) rfl
    (fun i _ j _ e => sep _ i.2 _ j.2 (fun u => e (Subtype.ext u)))
  rw [card_attach] at p
  refine ⟨T,?_,g,p⟩
  intro U u
  obtain ⟨h,v⟩ := mem_filter.mp (d u)
  exact mem_filter.mpr ⟨word_charge a h,v⟩

end Sketch
end BGT.Gap.Power.Rotations
