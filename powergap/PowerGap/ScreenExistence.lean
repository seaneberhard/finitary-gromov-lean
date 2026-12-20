/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenCosts
public import PowerGap.BinPrice

/-! All independent choices are made before the relative matrix on which the detector is tested. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem build_screen {B : Type} [Fintype B] (bd : Fintype.card B = d*2)
    (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (qp : 0 < Q) (q : Q ≤ t^1100461) (lower : 3 ≤ h) (upper : h ≤ 2000000)
    (high : 4 ≤ k) (long : 3 < l) (span : l < j) :
    Nonempty (Screen B Q (2^(t^j)) (d*t^h) (t^12) t (invPower t k) (tower t l)⁻¹) := by
  have tp : 0 < t := by omega
  have np : 0 < d*t^h := by positivity
  have wide := width_pos big
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [bd]; positivity)
  have ht : 128 ≤ 2^(t^j) := by
    have u := large_tower big (show 3 ≤ j by omega)
    unfold tower at u
    exact_mod_cast u
  obtain ⟨f⟩ := weighted_interpolator (Fin (width t)) ht qp np
    (by rw [Fintype.card_fin]; exact bins_fit big q dim upper)
  obtain ⟨p,g⟩ := bin_tuples big (tests_fit big q) (B := B) (N := d*t^h)
    (stamp_price big q lower bd)
  refine ⟨⟨f,p,g,⟨0,wide⟩,np,arc_sparse big high,?_,(inv_pos.mpr (tower_pos _ _)).le,
    ?_,by positivity⟩⟩
  · rw [show (↑(2^(t^j):ℕ):ℝ) = tower t j by simp [tower]]
    exact screen_room big q np long span
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (large_tower big long.le))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
