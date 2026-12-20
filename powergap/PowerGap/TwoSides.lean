/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Trial

/-! Lowering the volume in two different subproblems. A nonidentity
element pays for a quotient step. A return of the full ball gives a
strict volume drop on the kernel side. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Least
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

set_option exponentiation.threshold 25000000

variable {G : Type} [Group G] [DecidableEq G] {S X Y : Finset G}
  {L w W : ℕ} (v : Least S L W w)

include v

theorem ker_chain (big : 64 ≤ L) (le : w ≤ L)
    (y : Alphabet Y) (inclusion : Y^(2*L^5021) ⊆ S^(target L)) :
    ShortChain (S^(target L)) (gen Y) := by
  have p : 0 < L := by omega
  have len : target L < budget L w := by
    have a : 2*L^5020 < L*L^5020 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    unfold target budget
    rw [pow_succ' L 5020]
    omega
  have fit : budget L w ≤ 2*L^5021 := by
    have a := (Nat.mul_le_mul_right L le).trans
      ((sq L).symm.le.trans (Nat.pow_le_pow_right p (by decide : 2 ≤ 5021)))
    unfold budget
    omega
  have inc := (pow_subset_pow_right y.unit fit).trans inclusion
  have drop := lt_of_le_of_lt (card_le_card inc) (strict_card v.alpha len v.miss)
  have series := v.prior_series y v.limit (drop.trans v.cap) drop
  exact series.mono ((pow_subset_pow_right y.unit len.le).trans inc)

theorem quotient_chain {F : Type} [Group F] [DecidableEq F] (q : G →* F)
    {x : G} (hx : x ∈ S^L) (zero : x ∈ q.ker) (ne : x ≠ 1) :
    ShortChain ((S.image q)^(target L)) (gen (S.image q)) := by
  have wp := v.wp
  have room : budget L (w-1) + L ≤ budget L w := by
    unfold budget
    rw [add_assoc,← Nat.succ_mul,show (w-1).succ = w by omega]
  have e := image_half v.alpha room hx zero ne
  have b : ((S.image q)^budget L (w-1)).card < 2^(w-1) := by
    have a := e.trans_lt v.cap
    have c : (2:ℕ)^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel wp]
    rw [c] at a
    omega
  have y := alpha_image q v.alpha
  have p : 0 < ((S.image q)^budget L (w-1)).card :=
    card_pos.mpr ⟨1,one_mem_pow y.unit⟩
  exact v.prior_series y ((Nat.sub_le _ _).trans v.limit) b (by omega)

theorem no_normal (top : gen S = ⊤) (sub : X ⊆ S^(target L))
    (norm : gen S ≤ Subgroup.normalizer (gen X)) (chain : ShortChain (S^(target L)) (gen X))
    {x : G} (hx : x ∈ S^L) (inside : x ∈ gen X) : x = 1 := by
  classical
  have : (gen X).Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (top.ge.trans norm))
  let q := QuotientGroup.mk' (gen X)
  have ker : gen X = q.ker := (QuotientGroup.ker_mk' _).symm
  by_contra ne
  have a := v.quotient_chain q hx (ker.le inside) ne
  exact v.bad (splice q v.alpha ker sub chain a le_rfl)

end BGT.Gap.Power.Least
