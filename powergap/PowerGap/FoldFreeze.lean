/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldBound

/-! The preliminary reduction when relative motions on the frozen part are bounded. -/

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
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable {g B w y : ℕ} {centers : Finset (E →L[ℝ] E)}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem symmetric_inverse (T : Finset (Rot E)) : (symmetric T)⁻¹ = symmetric T := by
  unfold symmetric
  rw [Finset.inv_insert,inv_one]
  have h : ∀ X ∈ T ∪ T⁻¹, X⁻¹ ∈ T ∪ T⁻¹ := by
    intro X x
    rcases mem_union.mp x with v|v
    · exact mem_union_right _ (Finset.mem_inv.mpr ⟨X,v,rfl⟩)
    obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp v
    rw [inv_inv]
    exact mem_union_left _ y
  congr 1
  ext X
  constructor
  · intro x
    obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp x
    exact h _ y
  exact fun x => Finset.mem_inv.mpr ⟨X⁻¹,h X x,inv_inv _⟩

def firstLength (t : ℕ) := (1+1)*2^(t^8)

theorem freeze (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n) (fineK : k+t^7 ≤ 2^(t^2))
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t)
    (clock : 2^h = t^10) (wp : 1 ≤ w) (wn : w ≤ n)
    (sym : C⁻¹ = C)
    (cover : ∀ U ∈ C^((1+1)*2^(t^16*w)), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*w))⁻¹)
    (size : centers.card ≤ 2^(y*w))
    (ne : S.Nonempty) (initial : S ⊆ C) (sep : UDSeparated S (invPower n 300))
    (tight : ∀ U ∈ S, ∀ V ∈ S, Motion P b (U⁻¹*V) (1/4)) :
    ∃ T ⊆ nearby P b C (firstLength t) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 300) ∧
      S.card ≤ T.card^(t^4)*2^moveCost (finrank ℝ E) t y g m h := by
  have inside : S ⊆ C^1 := by rwa [pow_one]
  let R : S → Rot E := fun U => U.1
  let D := relatives S.attach R
  have a₀ : D ⊆ C^(1+1) := by
    intro U u
    obtain ⟨x,_,z,_,rfl⟩ := unpack u
    exact sym_word_mul (sym_word_inv sym (inside x.2)) (inside z.2)
  have z : ∀ X ∈ D, Motion P b X (1/4) := by
    intro U u
    obtain ⟨x,_,z,_,rfl⟩ := unpack u
    exact tight _ x.2 _ z.2
  have ask (U) (u : U ∈ D^(2^(t^16*w))) :=
    cover U (word_charge a₀ u)
  rw [pow_mul (2:ℕ) y w] at size
  obtain ⟨T,d,dist,c⟩ := displacement act (fun _ e => closed_word sub (a₀ e)) big lo hi
    dim fineK ks slots width gain kn words enough steps clock wp wn ask size
    (Nat.one_le_pow _ _ (by decide)) z (attach_nonempty_iff.mpr ne) (R := R) rfl
    (fun i _ j _ e => sep _ i.2 _ j.2 (fun u => e (Subtype.ext u)))
  dsimp only at c
  rw [card_attach,move_cost] at c
  refine ⟨T,?_,dist,c⟩
  intro U u
  obtain ⟨x,z'⟩ := mem_filter.mp (d u)
  exact mem_filter.mpr ⟨word_charge a₀ x,z'⟩

end ShortProbes
end BGT.Gap.Power.Rotations
