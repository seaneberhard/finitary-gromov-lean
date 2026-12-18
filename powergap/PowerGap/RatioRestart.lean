/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioMinimal

/-! A dense set of letters with small displacement pays for the return in a subgroup. The gain in logarithmic radius need only be large enough to compensate the relative cost at the target exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

theorem pay {a : ℝ} (up : 0 ≤ u) (cp : 0 ≤ c) (ha : 1 ≤ a)
    (loss : 1+η ≤ a^α) :
    (1+η)*(c*u^α) ≤ c*(a*u)^α := by
  have ap : 0 ≤ a := by linarith
  rw [Real.mul_rpow ap up,mul_left_comm c]
  exact mul_le_mul_of_nonneg_right loss (by positivity)

namespace First
variable (v₀ : First S D u α c b)
include v₀

theorem close_radius (large : 10 ≤ u) : log D ≤ 2*u := by
  have bound : ((D/2:ℕ):ℝ) < 4 * exp u := by
    by_contra! big
    have good := v₀.earlier (show Admissible S (D/2) u α c b from
      ⟨v₀.letters,Reserve.fresh v₀.reserve.pos big,v₀.low,
        (mass_mono v₀.letters (by omega)).trans v₀.cap⟩) v₀.strict
    exact v₀.bad (ShortChain.mono good (pow_subset_pow_right v₀.letters.unit (by omega)))
  have cp : 10 ≤ exp u := by linarith only [large,Real.add_one_le_exp u]
  have drop : (D:ℝ) ≤ 2*((D/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show D ≤ 2*(D/2)+1 by omega)
  have le : (D:ℝ) ≤ exp (2*u) := by
    rw [two_mul,Real.exp_add]
    nlinarith only [drop,bound,cp]
  exact (Real.log_le_iff_le_exp (by exact_mod_cast v₀.positive)).mpr le

theorem spend (cp : 0 < c) (large : 10 ≤ u) (low : 10^8/c ≤ u)
    (high : 2 ≤ α) : 10^7*log D ≤ c*u^α := by
  have p : 1 ≤ u := by linarith
  have e : u^2 ≤ u^α := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num; exact high)
  apply le_trans _ (mul_le_mul_of_nonneg_left e cp.le)
  have a := (div_le_iff₀ cp).mp low
  linarith only [v₀.close_radius large,p,mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ u)]

theorem return_chain {a : ℝ} (cp : 0 ≤ c) (ha : 1 ≤ a)
    (loss : 1+η ≤ a^α)
    (e : Alphabet E) (ys : Y ⊆ E) (short : E^(2*r+1) ⊆ S^(D/2))
    (dense : log S.card ≤ log E.card + η*(c*u^α))
    (long : 4 * exp (a*u) ≤ r) :
    ShortChain (S^(D/2)) (gen Y) := by
  obtain ⟨A,letters,h,sub,cap⟩ :=
    restart_section v₀.letters e ys short (by omega : D/2 ≤ D) dense
  have up := v₀.reserve.pos
  have next : u ≤ a*u := le_mul_of_one_le_left up ha
  have bound : mass A r ≤ c*(a*u)^α := by
    apply cap.trans
    apply (add_le_add_left v₀.cap _).trans
    rw [← one_add_mul]
    exact pay up cp ha loss
  have a' : Admissible A r (a*u) α c b :=
    ⟨letters,Reserve.fresh (up.trans next) long,v₀.low.trans next,bound⟩
  have good := v₀.earlier a' ((card_le_card sub).trans_lt v₀.strict)
  rw [← h]
  exact ShortChain.mono good ((pow_subset_pow_right letters.unit (by omega : r/2 ≤ r)).trans sub)

theorem factor {q : G →* F} (step : d+w ≤ D) (drop : d+1 ≤ D)
    (cost : (D:ℝ) ≤ d + √D/2)
    {x : G} (hx : x ∈ S^w) (hker : x ∈ q.ker) (ne : x ≠ 1)
    (small : mass S D + log (S.image q).card ≤ √D/4) :
    Good (S.image q) d := by
  obtain ⟨h,lo,lt⟩ := image_reserve v₀.letters v₀.reserve step drop cost hx hker ne small
  exact v₀.earlier ⟨alpha_image q v₀.letters,h,v₀.low,lo.trans v₀.cap⟩ lt

theorem trivial {q : G →* F} (ker : gen X = q.ker) (sub : X ⊆ S^(D/2))
    (chain : ShortChain (S^(D/2)) (gen X))
    (step : d+w ≤ D) (drop : d+1 ≤ D) (cost : (D:ℝ) ≤ d + √D/2)
    (small : mass S D + log (S.image q).card ≤ √D/4)
    {x : G} (hx : x ∈ S^w) (inside : x ∈ gen X) : x = 1 := by
  by_contra ne
  have upper := v₀.factor step drop cost hx (ker.le inside) ne small
  exact v₀.bad (splice q v₀.letters ker sub chain upper (by omega))

end First

end BGT.Gap.Power.Ratio
