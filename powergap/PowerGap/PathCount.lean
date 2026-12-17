/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Binary

/-! Count along the chain by translating a finite subset of the bottom.
The first differing coset is detected before moving up the next step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped Pointwise commutatorElement

open Walks Finset

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {H P X Y : Subgroup G} {m L D i n r : ℕ}

namespace Path

/-- The subgroup P contains all possible stationary steps. -/
theorem count (f : Path S H m L n X Y) (s : Alphabet S)
    (stable : ∀ C : Subgroup G, C ≤ H → (∀ p : ℕ, p.Prime → C ≤ stepSubgroup H C p) → C ≤ P)
    (out : ¬Y ≤ P) {B : Finset G} (sub : B ⊆ S^r) (low : ∀ x ∈ B, x ∈ Y) :
    ∃ C ⊆ S^(L*n+r), (∀ x ∈ C, x ∈ X) ∧ C.card = 2^n * B.card := by
  induction f generalizing B r with
  | @single X Y norm inside small step =>
    obtain ⟨j,_,sz,T,_,ts,e⟩ := small
    have ex : ∃ x ∈ T, x ∉ Y := by
      by_contra! no
      have le : X ≤ Y := e ▸ gen_le.mpr no
      have mem := stable X inside fun p hp => le.trans (step p hp)
      exact out (((step 2 (by decide)).trans (step_le _ _ _)).trans mem)
    obtain ⟨x,hx,outx⟩ := ex
    have down : Y ≤ X := (step 2 (by decide)).trans (step_le _ _ _)
    refine ⟨B ∪ B.image (fun y => x*y),?_,?_,?_⟩
    · rw [mul_one]
      apply union_subset (sub.trans (pow_subset_pow_right s.unit (by omega)))
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact mem_power_le s.unit (ts hx) (sub hy) (by omega)
    · intro t ht
      rcases mem_union.mp ht with w|w
      · exact down (low _ w)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp w
      exact X.mul_mem (e ▸ letter hx) (down (low _ hy))
    rw [extend_code outx low,pow_one]
  | @join i j X Y Z u l hu hl =>
    obtain ⟨C,cs,inC,size⟩ := hl out sub low
    have outside : ¬Y ≤ P := fun le => out (l.down.trans le)
    obtain ⟨W,ws,inW,nw⟩ := hu outside cs inC
    rw [mul_add,add_assoc,pow_add (2:ℕ) i j,mul_assoc]
    exact ⟨W,ws,inW,by rw [nw,size]⟩

theorem stop (f : Path S H m L n X Y) (s : Alphabet S)
    (stable : ∀ C : Subgroup G, C ≤ H → (∀ p : ℕ, p.Prime → C ≤ stepSubgroup H C p) → C ≤ P)
    (enough : m ≤ n) (room : L*n ≤ D) (cap : (S^D).card < 2^m) : Y ≤ P := by
  by_contra bad
  obtain ⟨C,cs,_,sz⟩ := f.count s stable bad (r := 0)
    (show ({1} : Finset G) ⊆ S^0 by simp) (by simp)
  rw [add_zero] at cs
  rw [card_singleton,mul_one] at sz
  exact cap.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) enough).trans
    (sz.ge.trans (card_le_card (cs.trans (pow_subset_pow_right s.unit room)))))

end Path
end BGT.Gap.Power
