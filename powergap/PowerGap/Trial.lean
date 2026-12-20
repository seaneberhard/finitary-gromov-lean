/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Splice
public import PowerGap.Angles
public import GrowthGap.GapSelection

/-! A least counterexample at a fixed scale. The radius includes an
explicit reserve to pay for quotienting. Thinning and rebasing preserve
the series obstruction without increasing the volume. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

set_option exponentiation.threshold 25000000

def budget (L w : ℕ) := L^5021 + w*L

def target (L : ℕ) := 2*L^5020

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {L m k w a W : ℕ}

def Failed (L W a : ℕ) : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : DecidableEq F) (T : Finset F) (u : ℕ),
    u ≤ W ∧ Alphabet T ∧ (T^(budget L u)).card < 2^u ∧
      (T^(budget L u)).card = a ∧ ¬ ShortChain (T^(target L)) (gen T)

structure Least (S : Finset G) (L W w : ℕ) : Prop where
  alpha : Alphabet S
  limit : w ≤ W
  cap : (S^(budget L w)).card < 2^w
  bad : ¬ ShortChain (S^(target L)) (gen S)
  prior : ∀ a < (S^(budget L w)).card, ¬ Failed L W a

theorem least (h : Failed L W a) :
    ∃ (F : Type) (_ : Group F) (_ : DecidableEq F) (T : Finset F) (u : ℕ),
      Least T L W u := by
  classical
  have ex : ∃ a, Failed L W a := ⟨a,h⟩
  obtain ⟨F,g,d,T,u,l,s,c,e,b⟩ := Nat.find_spec ex
  refine ⟨F,g,d,T,u,s,l,c,b,?_⟩
  rw [e]
  exact fun _ lt => Nat.find_min ex lt

namespace Least

variable (v : Least S L W w)

include v

theorem prior_series {F : Type} [Group F] [DecidableEq F] {T : Finset F} {u : ℕ}
    (t : Alphabet T) (lim : u ≤ W) (cap : (T^(budget L u)).card < 2^u)
    (drop : (T^(budget L u)).card < (S^(budget L w)).card) :
    ShortChain (T^(target L)) (gen T) := by
  by_contra b
  exact v.prior _ drop ⟨F,_,_,T,u,lim,t,cap,rfl,b⟩

theorem miss : ¬ ∀ x ∈ gen S, x ∈ S^(target L) := fun p => v.bad (.start p)

theorem out : ∃ x ∈ S^(target L+1), x ∉ S^(target L) :=
  Finset.not_subset.mp fun h => v.miss (Squared.stable_ball v.alpha h)

theorem wp : 0 < w := by
  have p : 0 < (S^(budget L w)).card := card_pos.mpr ⟨1,one_mem_pow v.alpha.unit⟩
  by_contra! z
  have c := v.cap
  rw [Nat.eq_zero_of_le_zero z] at c p
  rw [pow_zero] at c
  omega

theorem thin (room : w ≤ budget L w) :
    ∃ T : Finset G, Least T L W w ∧ T.card ≤ 2*w+1 := by
  have low := lt_of_le_of_lt (card_le_card (pow_subset_pow_right v.alpha.unit room)) v.cap
  obtain ⟨T,sub,t,eq,size⟩ := small_generators v.alpha low
  have le : (T^(budget L w)).card ≤ (S^(budget L w)).card :=
    card_le_card (pow_subset_pow_left sub)
  refine ⟨T,⟨t,v.limit,le.trans_lt v.cap,?_,fun j hj => v.prior j (hj.trans_le le)⟩,size⟩
  intro a
  apply v.bad
  rw [← eq]
  exact a.mono (pow_subset_pow_left sub)

theorem base :
    ∃ T : Finset (gen S), Least T L W w ∧ T.card = S.card ∧ gen T = ⊤ := by
  obtain ⟨T,t,top,size,eq,back⟩ := rebase v.alpha
  refine ⟨T,⟨t,v.limit,?_,fun a => v.bad (back _ a),?_⟩,size,top⟩
  · rw [eq]
    exact v.cap
  rw [eq]
  exact v.prior

end Least

end BGT.Gap.Power
