/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCover

/-! A relative diameter estimate for an arbitrary short series and any subgroup of small diameter. In particular normality of the small-diameter subgroup is unnecessary. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

theorem relative_diameter (s : Alphabet S)
    (chain : ShortChain (S^L) H) (orders : ShortOrders (S^L) o) (op : 0 < o)
    (room : L*o*(w+1)+h ≤ D) (cap : (S^D).card < 2^w*E.card)
    (small : ∀ x ∈ gen E, x ∈ S^h) : ∀ x ∈ H, x ∈ S^D := by
  have le := Nat.le_mul_of_pos_right L op
  have count : Counted S E (L*o) h w H := by
    induction chain with
    | @start H sh =>
      refine ⟨0,Nat.zero_le _,?_,E,?_,?_,by simp⟩
      · intro x hx
        exact ⟨x,s.pad (sh x hx) (by simpa),by simp⟩
      · simpa using (show E ⊆ S^h from fun _ hx => small _ (letter hx))
      intro x hx
      exact ⟨1,H.one_mem,by simpa using (letter hx : x ∈ gen E)⟩
    | cover _ sub norm c ih =>
      exact ih.step s room cap sub norm (c.mono (pow_subset_pow_right s.unit le))
    | cyclic _ _ hg norm ih =>
      exact ih.step s room cap (base_le _ _) (extend_le Subgroup.le_normalizer norm)
        (orders.cyclic s hg norm)
  obtain ⟨i,hi,c,_⟩ := count
  intro x hx
  obtain ⟨y,hy,u⟩ := c _ hx
  have l := (Nat.add_le_add_right (Nat.mul_le_mul_left (L*o) (Nat.succ_le_succ hi)) h).trans room
  simpa using s.pad (mem_power hy (small _ u)) l

end BGT.Gap.Power.Ratio
