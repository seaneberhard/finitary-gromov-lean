/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandWords
public import PowerGap.SummandNoStart

/-! Set up the plane uniformly over one gap before partitioning the conjugators. -/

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

set_option exponentiation.threshold 4000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

theorem Parameters.envelope (s : Parameters t e i (finrank ℝ E) b)
    (base : Rotations.splitAt e+20 ≤ b)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (left : ∀ j, ∀ V ∈ T^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i (T^horizon t) J) :
    let F := T^(2^(t^117300))
    ∃ P : Submodule ℝ E,
      PlaneBounds J K F (F^4) (F^(2^(t^117680))) P (t^b) (tower t 117670)⁻¹ (tower t 117600)⁻¹
        (tower t 117640)⁻¹ 1 (tower t 117560)⁻¹ (invPower (t^300001) 5)
          (wordEps (t^117300)) := by
  let F := T^(2^(t^117300))
  have u : 1 ∈ F := one_mem_pow one
  have v : F⁻¹ = F := by unfold F;rw [← inv_pow,sym]
  have arc := s.control base sc z (access s.big one left)
  have h := grow s.big (Nat.zero_le _)
  refine s.plane arc (fun _ j _ a _ w => conjugates s.big u v j a w)
    (fun _ m => left _ _ m) ?_ ?_ ?_ (fun _ x _ y => bracket v x y)
  · intro X x
    exact pow_subset_pow_right u (show 1 ≤ 2^(t^117680) by omega) (by rwa [pow_one])
  · exact fun _ x _ y => pow_subset_pow_right u (by omega) (diff v x y)
  exact fun _ x _ y => pow_subset_pow_right u (by decide) (diff v x y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem inclusion (one : 1 ∈ T) (p : 0 < k) : T ⊆ T^k := by
  intro X x
  exact pow_subset_pow_right one (show 1 ≤ k from p) (by rwa [pow_one])

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem six (big : 600001 ≤ t) : 6 ≤ (2:ℕ)^(t^117680) := by
  have h := grow big (show 1 ≤ (2:ℕ)^(t^117660) from one_le_pow₀ (by decide))
  omega

end Summand

end Sketch
end BGT.Gap.Power.Rotations
