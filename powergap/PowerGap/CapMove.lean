/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapChain

/-! A displacement estimate valid on every shorter symmetric alphabet. -/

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

variable {g B w y β : ℕ} {centers : Finset (E →L[ℝ] E)} {ν : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def MovesWithin (C : Finset (Rot E)) (P : ∀ i, Rot E → Rot (F' i))
    (l t k : ℕ) (ν : ℝ) (β : ℕ) : Prop :=
  ∀ {D : Finset (Rot E)} {a r : ℕ}, r*a ≤ l → D ⊆ C^r → 1 ∈ D → D⁻¹ = D →
    MoveAt D P a t k ν β

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem MovesWithin.self (shift : MovesWithin C P l t k ν β) (one : 1 ∈ C) (sym : C⁻¹ = C) :
    MoveAt C P l t k ν β :=
  shift (by rw [one_mul] : 1*l ≤ l) (by rw [pow_one]) one sym

theorem moves_from_cover (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n) (fineK : k+t^7 ≤ 2^(t^2))
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t)
    (clock : 2^h = t^10) (wp : 1 ≤ w) (wn : w ≤ n)
    (one : 1 ∈ C)
    (cover : ∀ U ∈ C^((l+l)*2^(t^16*w)), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*w))⁻¹)
    (size : centers.card ≤ 2^(y*w)) :
    MovesWithin C P l t k (invPower n 300) (moveCost (finrank ℝ E) t y g m h) := by
  intro D a r len inside id inv a' al S b ne start sep tight
  have lim : r*((a+a)*2^(t^16*w)) ≤ (l+l)*2^(t^16*w) := by
    rw [← mul_assoc, mul_add r a a]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add len len)
  exact move_from_cover (l:=a) act (fun _ b => closed_word sub (inside b)) big lo hi dim fineK ks
    slots width gain kn words enough steps clock wp wn id inv
    (fun U u => cover U (pow_subset_pow_right one lim (word_charge inside u))) size al ne start sep tight

end ShortProbes
end BGT.Gap.Power.Rotations
