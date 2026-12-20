/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Retained
public import GrowthGap.WalkRotation
public import GrowthGap.GapAlphabet

/-! Local linear data from a single ball. The rank is linear in the
logarithm of the volume divided by the logarithm of the radius.
The vector realizing the normalized displacements has finite support. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {L k m : ℕ}

set_option exponentiation.threshold 25000000

/-- A projection of the finite permutation window, together with a
vector which realizes its displacement cocycle on all short words. -/
structure Compression (S : Finset G) (L k : ℕ) where
  ne : S.Nonempty
  W : Window (Law.uniform S ne) ↥(S^(16*L^5020)) (L^5020)
  F : Wave.Source W L (((L:ℝ)^5000)⁻¹)
  Z : Slice (F.orbit W.pos le_rfl) (2*k+4) (((L:ℝ)^1600)⁻¹)
  rank : Z.Q.rank ≤ 2*k+4
  keep : ∀ s ∈ S, len ((1-Z.Q) *ᵥ W.jump F.v s) ≤ ((L:ℝ)^24)⁻¹

/-- A one-ball criterion for a low-rank approximation retaining the
displacement of every generator. No finiteness assumption on the group. -/
theorem compression (s : Alphabet S) (big : 64 ≤ L) (e : L = 2^m)
    (cost : 8*(k+1)*m ≤ L) (kp : 0 < k) (small : 2*k+4 ≤ L)
    (size : S.card ≤ L) (cap : (S^(16*L^5020)).card < L^k)
    (out : ∃ x ∈ S^(2*L^5020+1), x ∉ S^(2*L^5020)) :
    Nonempty (Compression S L k) := by
  have lp : 0 < L := by omega
  have ne : S.Nonempty := ⟨1,s.unit⟩
  let P := Law.uniform S ne
  have sym : P.Symm := Law.uniform_symm ne s.inv
  have ctrl : P.Controls L := Law.controls_uniform ne (by exact_mod_cast size)
  obtain ⟨W⟩ := window_exists (P := P) s.unit s.inv (by positivity : 0 < L^5020)
  have dim : Fintype.card ↥(S^(16*L^5020)) ≤ L^k := by simpa using cap.le
  have vol : (P.dom^(4*L^5020)).card < L^k := lt_of_le_of_lt
    (card_le_card (pow_subset_pow_right s.unit (by omega : 4*L^5020 ≤ 16*L^5020))) cap
  obtain ⟨F,Z,rk,n⟩ := Test.letter_window W big e cost kp small sym ctrl size dim vol out
  exact ⟨⟨ne,W,F,Z,rk,n⟩⟩

namespace Compression

variable (M : Compression S L k)

abbrev O := M.F.orbit M.W.pos le_rfl

theorem jump_word {n : ℕ} (hn : n ≤ 4*L^5020) {x : G} (hx : x ∈ S^n) :
    len (M.O.b x) ≤ n * (L:ℝ) := M.O.q_bound hn hx

theorem leak_word {n : ℕ} (hn : n ≤ L^5020) {x : G} (hx : x ∈ S^n)
    {v : ↥(S^(16*L^5020)) → ℝ} (fix : M.Z.Fixed v) :
    len (M.O.U x *ᵥ v - M.Z.Q *ᵥ M.O.U x *ᵥ v) ≤
      n * ((L:ℝ)^1600)⁻¹ * len v := M.Z.leak hn hx fix

end Compression

end BGT.Gap.Power
