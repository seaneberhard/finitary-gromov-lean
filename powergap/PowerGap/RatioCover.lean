/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCosets

/-! Count subnormal steps that enlarge the orbit of a coset. The multiplication by E is spent once, even if there are arbitrarily many steps that do not enlarge the orbit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

omit [DecidableEq G] in
theorem same_cover (c : ShortCover X U H) (all : ∀ x ∈ K, Meets H U x) :
    ShortCover X U K := by
  intro x hx
  obtain ⟨t,ht,u⟩ := all x hx
  obtain ⟨y,hy,v⟩ := c _ ht
  exact ⟨y,hy,by simpa using U.mul_mem v u⟩

def Counted (S E : Finset G) (a h w : ℕ) (H : Subgroup G) : Prop :=
  ∃ i ≤ w, ShortCover (S^(a*(i+1))) (gen E) H ∧
    ∃ X : Finset G, X ⊆ S^(a*i+h) ∧ (∀ x ∈ X, Meets H (gen E) x) ∧ X.card = 2^i*E.card

theorem Counted.step (s : Alphabet S) (ih : Counted S E a h w H)
    (room : a*(w+1)+h ≤ D) (cap : (S^D).card < 2^w*E.card)
    (le : H ≤ K) (norm : K ≤ Subgroup.normalizer H) (c : ShortCover (S^a) H K) :
    Counted S E a h w K := by
  obtain ⟨i,hi,prev,X,inc,ins,sz⟩ := ih
  by_cases same : ∀ x ∈ K, Meets H (gen E) x
  · exact ⟨i,hi,same_cover prev same,X,inc,fun x hx => (ins _ hx).lift le,sz⟩
  obtain ⟨t,ht,tk,out⟩ := missing_letter c le norm same
  have enough : a*i+h ≤ D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left a (hi.trans (Nat.le_succ _))) h).trans room
  have lt : i < w := by
    by_contra! rev
    have m := (card_le_card (inc.trans (pow_subset_pow_right s.unit enough))).trans_lt cap
    rw [sz] at m
    exact m.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) rev))
  refine ⟨i+1,lt,?_,X ∪ X.image (fun x => t*x),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := c _ hx
    obtain ⟨z,hz,hz'⟩ := prev _ hyx
    rw [Nat.mul_succ a (i+1),add_comm]
    exact ⟨_,mem_power hy hz,by rwa [mul_inv_rev,mul_assoc]⟩
  · intro x hx
    rcases mem_union.mp hx with u|v
    · exact s.pad (inc u) (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_succ _)) _)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp v
    rw [Nat.mul_succ,add_comm (a*i),add_assoc]
    exact mem_power ht (inc hy)
  · intro x hx
    rcases mem_union.mp hx with u|v
    · exact (ins _ u).lift le
    obtain ⟨y,hy,rfl⟩ := mem_image.mp v
    exact ((ins _ hy).lift le).shift tk
  rw [Meets.double (norm tk) out ins,sz,pow_succ',mul_assoc]

end BGT.Gap.Power.Ratio
