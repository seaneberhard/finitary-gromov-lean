/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkBridge
public import PowerGap.LocalAmbient

/-! Select a window of lengths where fine records are controlled by a previous coarse packing. -/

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

variable {v w B : ℕ}

omit [Nontrivial E] in
theorem chunk_window (one : 1 ∈ C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^14900000) (dim : finrank ℝ E ≤ n) (vg : 16 ≤ v) (wp : 0 < w)
    (endpt : n^3 < (v/2)^r*B) (len : w^r ≤ l)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (sub : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card) :
    ∃ m A b, m*w ≤ l ∧ B ≤ b ∧ A ⊆ C^m ∧ UDSeparated A (invPower n 5) ∧
      2^b ≤ A.card ∧ ∀ T ⊆ C^(m*w), UDSeparated T ε → T.card ≤ 2^(v*b) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  by_contra! bad
  have go (j : ℕ) (h : j ≤ r) :
      ∃ A ⊆ C^(w^j), UDSeparated A (invPower n 5) ∧ 2^((v/2)^j*B) ≤ A.card := by
    induction j with
    | zero => exact ⟨S,by simpa,sep,by simpa⟩
    | succ j ih =>
      obtain ⟨A,a,g,d⟩ := ih (by omega)
      have z : w^j*w ≤ l := by rw [← pow_succ];exact (Nat.pow_le_pow_right wp h).trans len
      have base : B ≤ (v/2)^j*B := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      obtain ⟨T,u,x,y⟩ := bad _ A _ z base a g d
      have e := u.trans (pow_subset_pow_right one z)
      obtain ⟨F,f,b,c⟩ := pay.raise (invPower_pos large _).le e x (by omega : 4 ≤ v) base y
      rw [pow_succ,pow_succ',mul_assoc]
      exact ⟨F,f.trans u,b,c⟩
  obtain ⟨A,_,g,d⟩ := go r le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) endpt).not_ge
    (d.trans (ambient_volume big lo hi dim g))

end Sketch
end BGT.Gap.Power.Rotations
