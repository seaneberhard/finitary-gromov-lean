/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioNormal

/-! Adjoining a fixed normal subgroup to each commutator level makes the relative generation bound available without changing the ordinary tier sets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open scoped commutatorElement
variable {T P U V : Finset G} {a j z : ℕ} {H : Subgroup G}

structure Padded (S X P : Finset G) (k r a n : ℕ) : Prop where
  s : Alphabet S
  x : Alphabet X
  norm : gen S ≤ Subgroup.normalizer (gen X)
  sub : X ⊆ S^r
  keep : spin S P k ⊆ X
  small : k ≤ r
  room : r*8^n ≤ a
  bound : (S^((2*k+a)*k+a)).card < 2^k*P.card

namespace Padded
variable (h : Padded S X P k r a n)
include h

theorem level (ji : j ≤ n) : tier S X k j ⊆ S^a :=
  (tier_size h.s h.sub h.small j).trans (pow_subset_pow_right h.s.unit
    ((Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide : 0 < 8) ji)).trans h.room))

theorem initial : X ⊆ S^a := h.level (Nat.zero_le _)

theorem pad : P ⊆ S^a := (spin_base h.s).trans (h.keep.trans h.initial)

theorem steady : gen S ≤ Subgroup.normalizer (gen (spin S P k)) :=
  thick_normal h.s h.pad Subset.rfl h.bound

theorem full (ji : j ≤ n) :
    gen S ≤ Subgroup.normalizer (gen (tier S X k j ∪ spin S P k)) := by
  cases j with
  | zero =>
    rw [tier,Finset.union_eq_left.mpr h.keep]
    exact h.norm
  | succ j =>
    have sz : 4*(r*8^j) ≤ a := by
      have u := (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide : 0 < 8) ji)).trans h.room
      rw [pow_succ,← mul_assoc] at u
      omega
    rw [tier,← spin_join]
    exact thick_normal h.s (union_subset ((tier_cross_sub h.s
      (tier_size h.s h.sub h.small j)).trans (pow_subset_pow_right h.s.unit sz)) h.pad)
        subset_union_right h.bound

theorem descend (ji : j+1 ≤ n) :
    gen (tier S X k (j+1) ∪ spin S P k) ≤ gen (tier S X k j ∪ spin S P k) := by
  rw [tier,gen_union]
  exact sup_le (bracket_back (h.full (by omega)) (gen_mono subset_union_left))
    (gen_mono subset_union_right)

theorem derived (ji : j+1 ≤ n) :
    ⁅gen (tier S X k j ∪ spin S P k),gen (tier S X k j ∪ spin S P k)⁆ ≤
      gen (tier S X k (j+1) ∪ spin S P k) := by
  have le := gen_power (h.level (by omega : j ≤ n))
  rw [gen_union]
  refine (derived_sup_le (le.trans h.steady)).trans (sup_le ?_ (gen_mono subset_union_right))
  apply bracket_in h.s (tier_alpha h.s h.x k j) le (h.full ji) (k := k)
  exact gen_mono subset_union_left

theorem lift (sub : S^a ⊆ E)
    (chain : ShortChain E (gen (tier S X k n ∪ spin S P k))) :
    ShortChain E (gen X) := by
  have inner (j) (hj : j ≤ n) : tier S X k j ∪ spin S P k ⊆ E :=
    (union_subset (h.level hj) (h.keep.trans h.initial)).trans sub
  suffices ∀ j ≤ n, ShortChain E (gen (tier S X k j ∪ spin S P k)) → ShortChain E (gen X)
    from this n le_rfl chain
  intro j hj
  induction j with
  | zero =>
    rw [tier,Finset.union_eq_left.mpr h.keep]
    exact id
  | succ j ih =>
    intro c
    apply ih (by omega)
    exact c.abelian (inner _ (by omega)) (inner _ hj) (h.descend hj) (h.derived hj)

end Padded

end BGT.Gap.Power.Ratio
