/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandLengths

/-! The same trace gap precludes a restart in the word envelope used after induction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] in
theorem no_start (big : 6000001 ≤ t) (span : Rotations.splitAt e+2*i+220 ≤ e)
    (one : 1 ∈ T) (level : 20 ≤ i)
    (none : GapAt t e i (T^horizon t) J) :
    ¬ HigherStart t (i-3) J ((T^(2^(t^1163900)))^4) := by
  have tight : arcThreshold t e ^ 2 < invPower t ((i-3+4+100)+(i-3+4+100)) := by
    rw [arcThreshold,sq,invPower_mul]
    exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega) (by norm_num))
  have room := depth big
  rintro (⟨V,v,hi,d⟩|⟨V,v,y,u⟩)
  · rw [← pow_mul,← pow_mul,← mul_assoc] at v
    exact tight.not_ge (d.trans (none.upper V (pow_subset_pow_right one room v) hi))
  rw [← pow_mul] at v
  have m := pow_subset_pow_right one (show 2^(t^1163900)*4 ≤ horizon t by omega) v
  have f := (y.trans (Complex.abs_re_le_norm (ctau J (op V)))).trans (none.lower V m u)
  exact ((lt_mul_of_one_lt_left (invPower_pos big (i+2))
    (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega : (i-3)+4 < i+2) (by norm_num))).not_ge f

end Summand

end Sketch
end BGT.Gap.Power.Rotations
