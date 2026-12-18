/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioBridge

/-! One coefficient and one large-radius threshold work simultaneously for every marking and every smaller positive power of the logarithm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R : ℝ}

def rel (S : Finset G) (R : ℝ) : ℝ := log (((S^⌊R⌋₊).card:ℝ) / S.card)

/-- Quantification over groups and over markings is inside the radius threshold. -/
def Uniform (α c : ℝ) (R : ℝ) : Prop :=
  ∀ {β : ℝ}, 0 < β → β ≤ α →
  ∀ {K : Type} [Group K] [DecidableEq K] (X : Finset K), Alphabet X →
  rel X R ≤ c*(log R)^β → ShortChain (X^⌊tenth R⌋₊) (gen X)

theorem Works.series (h : Works α c b) (p : 0 < c) (hp : 0 < α) :
    ∃ c' > 0, ∀ᶠ R : ℝ in atTop, Uniform α c' R := by
  let a := (1/20:ℝ)
  have ap : 0 < a := by unfold a; norm_num
  have lim : a < 1/10 := by unfold a; norm_num
  let c' := c*a^α/2
  have cp : 0 < c' := by unfold c'; positivity
  refine ⟨c',cp,?_⟩
  have large := ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (100/c'))
  filter_upwards [large,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (b/a))),
    fresh_room (by norm_num : (0:ℝ) < 1/10) lim, eventually_ge_atTop (1:ℝ)] with R lg logR room big
  change 100/c' ≤ (log R)^α at lg
  have low := (le_max_left _ _).trans logR
  have up : 0 ≤ log R := by linarith
  have bound : b ≤ a * log R := by
    rw [mul_comm]
    exact (div_le_iff₀ ap).mp ((le_max_right _ _).trans logR)
  have pos : 0 ≤ a * log R := mul_nonneg ap.le up
  have spare : 100 ≤ c'*(log R)^α := by
    rw [mul_comm]
    exact (div_le_iff₀ cp).mp lg
  intro β _ le K _ _ X s sz
  have massR : mass X ⌊R⌋₊ ≤ c*(a*log R)^α := by
    rw [mass_eq s,Real.mul_rpow ap.le up]
    have v : rel X R ≤ c'*(log R)^α := sz.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le low le) cp.le)
    change 100 + rel X R ≤ _
    unfold c' at spare v
    linarith only [spare,v]
  have sub := Nat.floor_mono (tenth_le big)
  have good := h (show Admissible X ⌊tenth R⌋₊ (a*log R) α c b from
    ⟨s,Reserve.fresh pos room,bound,(mass_mono s sub).trans massR⟩)
  exact ShortChain.mono good (pow_subset_pow_right s.unit (by omega))

theorem series_of_split {A B H T : ℕ} {C : ℝ}
    (bp : 0 < B) (le : B ≤ A) (lim : A ≤ 2*B) (len : H ≤ B)
    (start : 2*A+1 ≤ T)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^H)) (t^A) (2^(t^(A+B))))
    (p : 1 ≤ C) (power : 51/25 ≤ 1+(A:ℝ)/B) (alt : Split C) :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop, Uniform (1+(A:ℝ)/B) c R := by
  obtain ⟨c,cp,b,h⟩ := exists_working bp le lim len start packing p power alt
  exact h.series cp (by positivity)

end BGT.Gap.Power.Ratio
