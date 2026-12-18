/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Sections
public import PowerGap.Splice

/-! Strong induction on absolute ball cardinality with a relative hypothesis. The score and the adjusted logarithmic radius are independent of the size of the initial alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

/-- The witness budget only needs to be a proper fraction of the radius.
We will apply the criterion again at a tenth power of the final radius. -/
def Good (S : Finset G) (D : ℕ) : Prop := ShortChain (S^(D/2)) (gen S)

structure Admissible (S : Finset G) (D : ℕ) (u α c b : ℝ) : Prop where
  letters : Alphabet S
  reserve : Reserve D (volume S D) u
  low : b ≤ u
  cap : mass S D ≤ c*u^α

def Failure (α c b : ℝ) (m : ℕ) : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : DecidableEq K) (T : Finset K) (d : ℕ) (v : ℝ),
    Admissible T d v α c b ∧ (T^d).card = m ∧ ¬Good T d

structure First (S : Finset G) (D : ℕ) (u α c b : ℝ) : Prop
    extends Admissible S D u α c b where
  bad : ¬Good S D
  prior : ∀ a < (S^D).card, ¬Failure α c b a

theorem choose_first (h : Failure α c b n) :
    ∃ (K : Type) (_ : Group K) (_ : DecidableEq K) (T : Finset K) (d : ℕ) (v : ℝ),
      First T d v α c b ∧ gen T = ⊤ := by
  classical
  have e : ∃ a, Failure α c b a := ⟨n,h⟩
  obtain ⟨K,g,d,T,r,v,a,eq,bad⟩ := Nat.find_spec e
  obtain ⟨X,x,top,size,count,back⟩ := rebase a.letters
  have vol : volume X r = volume T r := by rw [volume,volume,count]
  refine ⟨gen T,_,_,X,r,v,⟨⟨x,?_,a.low,?_⟩,fun h => bad (back _ h),?_⟩,top⟩
  · rw [vol]
    exact a.reserve
  · rw [mass,vol,size]
    exact a.cap
  rw [count,eq]
  exact fun _ le => Nat.find_min e le

namespace First
variable (v₀ : First S D u α c b)
include v₀

theorem earlier {T : Finset F} (a : Admissible T d v α c b)
    (lt : (T^d).card < (S^D).card) : Good T d := by
  by_contra bad
  exact v₀.prior _ lt ⟨F,_,_,T,d,v,a,rfl,bad⟩

theorem lower : exp u ≤ D :=
  v₀.reserve.bound (volume_nonneg S D)

theorem log_lower : u ≤ log D :=
  v₀.reserve.log_le (volume_nonneg S D)

theorem positive : 0 < D :=
  Nat.cast_pos.mp ((exp_pos _).trans_le v₀.lower)

theorem miss : ¬ ∀ x ∈ gen S, x ∈ S^(D/2) := fun h => v₀.bad (.start h)

theorem strict : (S^(D/2)).card < (S^D).card :=
  strict_card v₀.letters (by have := v₀.positive; omega) v₀.miss

theorem escape : ∃ x ∈ S^(D/2+1), x ∉ S^(D/2) :=
  Finset.not_subset.mp fun h => v₀.miss (Squared.stable_ball v₀.letters h)

end First

end BGT.Gap.Power.Ratio
