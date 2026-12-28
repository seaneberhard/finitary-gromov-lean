/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldMotion
public import PowerGap.LocalChunkAll

/-! Counting the bits needed to pass from coarse motion to small motion. -/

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

def moveCost (d t y g m h : ℕ) :=
  (g*m*y+t^12*d)*h*(t^4+g*m*t^2)+t^15*d

theorem move_cost (d t y g m h u : ℕ) :
    (u*windowCost d t (2^y) g m h)^(t^4)*
      (windowCost d t (2^y) g m h ^ (g*m))^(t^2)*2^(t^15*d) =
      u^(t^4)*2^moveCost d t y g m h := by
  unfold moveCost windowCost
  have ineq : ((2^y)^(g*m)*2^(t^12*d))^h = (2:ℕ)^((g*m*y+t^12*d)*h) := by
    rw [← pow_mul,← pow_add,← pow_mul]
    congr 1
    ring
  rw [ineq,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  simp only [mul_assoc,← pow_add]
  congr 2
  ring

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def MoveAt (C : Finset (Rot E)) (P : ∀ i, Rot E → Rot (F' i))
    (l t k : ℕ) (ν : ℝ) (β : ℕ) : Prop :=
  ∀ {m : ℕ}, m ≤ l → ∀ {S : Finset (Rot E)} {b : Finset J}, S.Nonempty →
    S ⊆ C^m → UDSeparated S ν → Cluster P b S (1/2000+1/2000) →
    ∃ T ⊆ nearby P b C ((m+m)*2^(t^8)) ((2:ℝ)^k)⁻¹,
      UDSeparated T ν ∧ S.card ≤ T.card^(t^4)*2^β

variable {g B w y h : ℕ} {centers : Finset (E →L[ℝ] E)}

theorem move_from_cover (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n) (fineK : k+t^7 ≤ 2^(t^2))
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t)
    (clock : 2^h = t^10) (wp : 1 ≤ w) (wn : w ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (cover : ∀ U ∈ C^((l+l)*2^(t^16*w)), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*w))⁻¹)
    (size : centers.card ≤ 2^(y*w)) :
    MoveAt C P l t k (invPower n 300) (moveCost (finrank ℝ E) t y g m h) := by
  intro a al S b ne inside sep tight
  let R : S → Rot E := fun U => U.1
  let D := relatives S.attach R
  have a₀ : D ⊆ C^(a+a) := by
    intro U u
    obtain ⟨x,_,z,_,rfl⟩ := unpack u
    exact sym_word_mul (sym_word_inv sym (inside x.2)) (inside z.2)
  have z : ∀ X ∈ D, Motion P b X (1/4) := by
    intro U u
    obtain ⟨x,_,z,_,rfl⟩ := unpack u
    exact (tight.motion act (fun _ j => closed_word sub (inside j)) x.2 z.2).mono (by norm_num)
  have ask (U) (u : U ∈ D^(2^(t^16*w))) :=
    cover U (pow_subset_pow_right one (Nat.mul_le_mul_right _ (Nat.add_le_add al al))
      (word_charge a₀ u))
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
