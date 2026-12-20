/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Discrete

/-! A reduction to a separated local action, with an explicit inner-radius
target for the packing problem. The packing assertion is a hypothesis
of the induction step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

set_option exponentiation.threshold 25000000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {L m k z n w W : ℕ}

/-- Numerical side conditions for a single induction step. -/
structure Scale (L m k z : ℕ) : Prop where
  radix : L = 2^m
  cost : 8*(k+1)*m ≤ L
  positive : 0 < k
  dimension : 2*k+4 ≤ L
  thinning : 2*(m*k)+1 ≤ L
  room : ∃ n, TowerRoom L (m*k) z n

/-- The separation condition concerns all words in a ball, including
mixed products. The quantifier on the compression is explicit. -/
def Separated (M : Compression S L k) (z : ℕ) : Prop :=
  ∀ x ∈ S^z, M.Z.Near x (1/100) → x = 1

theorem TowerRoom.lower (h : TowerRoom L W z n) (le : w ≤ W) :
    TowerRoom L w z n where
  big := h.big
  length := (Nat.mul_le_mul_right _ (by omega : 2*w+z ≤ 2*W+z)).trans h.length
  sums := (Nat.mul_le_mul_left _ le).trans h.sums
  depth := h.depth

namespace Scale

variable (h : Scale L m k z)
include h

theorem big : 64 ≤ L := by obtain ⟨_,a⟩ := h.room; exact a.big

theorem bit_size : m*k ≤ L := by have := h.thinning; omega

theorem full : budget L (m*k) ≤ 2*L^5021 := by
  have e := h.big
  have p : 0 < L := by omega
  have a := (Nat.mul_le_mul_right L h.bit_size).trans
    ((sq L).symm.le.trans (Nat.pow_le_pow_right p (by decide : 2 ≤ 5021)))
  unfold budget
  omega

theorem enough : 16*L^5020 ≤ L^5021 := by
  have b := h.big
  rw [pow_succ' L 5020]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fail (s : Alphabet S) (cap : (S^(2*L^5021)).card < L^k)
    (bad : ¬ ShortChain (S^(target L)) (gen S)) :
    Failed L (m*k) (S^budget L (m*k)).card := by
  refine ⟨G,_,_,S,m*k,le_rfl,s,?_,rfl,bad⟩
  rw [pow_mul,← h.radix]
  exact (card_le_card (pow_subset_pow_right s.unit h.full)).trans_lt cap

theorem witness {a : ℕ} (f : Failed L (m*k) a) :
    ∃ (F : Type) (_ : Group F) (_ : DecidableEq F) (T : Finset F),
      Alphabet T ∧ gen T = ⊤ ∧ T.card ≤ L ∧ (T^(L^5021)).card < L^k ∧
      ¬ ShortChain (T^(target L)) (gen T) ∧ ∃ M : Compression T L k, Separated M z := by
  obtain ⟨F,g,d,S,w,v⟩ := least f
  have fit := v.limit.trans h.bit_size
  have room : w ≤ budget L w := fit.trans
    ((Nat.le_self_pow (by decide : 5021 ≠ 0) L).trans (Nat.le_add_right _ _))
  obtain ⟨A,c,q⟩ := v.thin room
  obtain ⟨T,t,size,top⟩ := c.base
  have sz : T.card ≤ L := by have := h.thinning; have := v.limit; omega
  have vol : (T^(L^5021)).card < L^k := by
    have cap := (card_le_card (pow_subset_pow_right t.alpha.unit
      (Nat.le_add_right (L^5021) (w*L)))).trans_lt t.cap
    have u : 2^w ≤ 2^(m*k) := Nat.pow_le_pow_right (by decide) t.limit
    rw [pow_mul,← h.radix] at u
    exact cap.trans_le u
  obtain ⟨M⟩ := compression t.alpha h.big h.radix h.cost h.positive h.dimension sz
    ((card_le_card (pow_subset_pow_right t.alpha.unit h.enough)).trans_lt vol) t.out
  obtain ⟨n,r⟩ := h.room
  exact ⟨gen A,_,_,T,t.alpha,top,sz,vol,t.bad,M,t.detects (r.lower t.limit) top M⟩

end Scale

/-- A discrete series criterion, before passage to real radii. -/
def Criterion (L k : ℕ) : Prop :=
  ∀ {F : Type} [Group F] [DecidableEq F] (T : Finset F), Alphabet T →
    (T^(2*L^5021)).card < L^k → ShortChain (T^(target L)) (gen T)

/-- The inner-ball bound that suffices for induction.
This is a definition, with no assertion that it holds at a given scale. -/
def Packing (L k z J b : ℕ) : Prop :=
  ∀ {F : Type} [Group F] [DecidableEq F] (T : Finset F), Alphabet T →
    gen T = ⊤ → T.card ≤ L → (T^(L^5021)).card < L^k →
    ∀ M : Compression T L k, Separated M z → (T^(2*J^5021)).card < J^b

theorem Scale.induction_step (h : Scale L m k z) {J b : ℕ} (smaller : J ≤ L)
    (pack : Packing L k z J b) (ih : Criterion J b) : Criterion L k := by
  intro G _ _ S s cap
  by_contra bad
  obtain ⟨F,g,d,T,t,top,sz,vol,miss,M,sep⟩ := h.witness (h.fail s cap bad)
  have c := ih T t (pack T t top sz vol M sep)
  exact miss (c.mono (pow_subset_pow_right t.unit
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left smaller 5020))))

end BGT.Gap.Power
