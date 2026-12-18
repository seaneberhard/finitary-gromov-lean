/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTrim
public import PowerGap.RatioRadii

/-! The relative series, virtual nilpotence, and the power-generator bound for every radius at least two. The same coefficient works throughout the certified interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

structure Conclusion (S : Finset G) (R : ℝ) : Prop where
  chain : ShortChain (S^witness R) (gen S)
  rank : PowerRank (gen S) ⌊2*rel S R/log R⌋₊
  virt : Virtual (gen S)

def Full (α c : ℝ) : Prop :=
  ∀ {β : ℝ}, 0 < β → β ≤ α → ∀ {R : ℝ}, 2 ≤ R →
    ∀ {G : Type} [Group G] [DecidableEq G] (S : Finset G), Alphabet S →
      rel S R ≤ c*(log R)^β → Conclusion S R

theorem large_conclusion (series : Uniform α c R) (p : Ready α c R)
    (cp : 0 < c) (bp : 0 < β) (le : β ≤ α) (s : Alphabet S)
    (cap : rel S R ≤ c*(log R)^β) : Conclusion S R := by
  have sh := series bp le S s cap
  have rp : 1 < R := by linarith only [p.large]
  have g : rel S R ≤ c*(log R)^α := cap.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p.logR le) cp.le)
  have d : ⌊2*rel S R⌋₊+1 ≤ ⌊tenth R⌋₊ := by
    apply Nat.le_floor
    push_cast
    have pos := rel_nn s rp.le
    linarith only [p.room,g,Nat.floor_le (by linarith : 0 ≤ 2 * rel S R)]
  have w : 2 ≤ ⌊tenth R⌋₊ := (le_max_left _ _).trans (witness_eq p.large).le
  obtain ⟨a,v⟩ := large_rank s w rp p.base d p.fit sh
  exact ⟨by rwa [witness_eq p.large],a,v⟩

theorem full_of_uniform (ap : 0 < α) (cp : 0 < c)
    (event : ∀ᶠ R : ℝ in atTop, Uniform α c R) : ∃ d > 0, Full α d := by
  obtain ⟨R₀,good⟩ := eventually_atTop.mp (event.and (eventually_ready (c := c) ap))
  obtain ⟨d,dp,dc,low⟩ := trim (α := α) cp R₀
  refine ⟨d,dp,?_⟩
  intro β bp le R hr G _ _ S s cap
  rcases le_or_gt R₀ R with l|l
  · obtain ⟨series,r⟩ := good R l
    exact large_conclusion series r cp bp le s (cap.trans
      (mul_le_mul_of_nonneg_right dc (Real.rpow_nonneg (by linarith only [r.logR]) _)))
  obtain ⟨a,rank,v⟩ := by_two s hr (cap.trans_lt (low β bp le R hr l))
  exact ⟨.start (fun x hx => s.pad (a x hx) (le_max_left _ _)),rank,v⟩

end BGT.Gap.Power.Ratio
