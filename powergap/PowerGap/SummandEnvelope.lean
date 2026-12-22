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

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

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


omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem inclusion (one : 1 ∈ T) (p : 0 < k) : T ⊆ T^k := by
  intro X x
  exact pow_subset_pow_right one (show 1 ≤ k from p) (by rwa [pow_one])

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem six (big : 6000001 ≤ t) : 6 ≤ (2:ℕ)^(t^796280) := by
  have h := grow big (show 1 ≤ (2:ℕ)^(t^796260) from one_le_pow₀ (by decide))
  omega

theorem Parameters.plane_of_control (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (arc : ArcControl E (D^(2^(t^796280))) J K (t^b) (tower t 796270)⁻¹ (tower t 796240)⁻¹ 1)
    (u : 1 ∈ D) (v : D⁻¹ = D) (left : ∀ V ∈ D, Commute J (op V)) :
    ∃ P : Submodule ℝ E,
      PlaneBounds J K D (D^4) (D^(2^(t^796280))) P (t^b) (tower t 796270)⁻¹ (tower t 796200)⁻¹
        (tower t 796240)⁻¹ 1 (tower t 796160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^795900)) := by
  have h := six s.big
  exact s.plane (D := D) (S := D^4) arc
    (fun _ j _ a _ w => conjugates s.big u v j a w)
    (fun _ m => left _ m) (inclusion u (by omega))
    (fun _ x _ y => pow_subset_pow_right u (by omega) (diff v x y))
    (fun _ x _ y => pow_subset_pow_right u (by decide) (diff v x y))
    (fun _ x _ y => bracket v x y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem symmetric_powers (sym : T⁻¹ = T) (n : ℕ) : (T^n)⁻¹ = T^n := by
  rw [← inv_pow,sym]

theorem Parameters.envelope (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (base : Rotations.splitAt e+20 ≤ b)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (left : ∀ j, ∀ V ∈ T^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i (T^horizon t) J) :
    let F := T^(2^(t^795900))
    ∃ P : Submodule ℝ E,
      PlaneBounds J K F (F^4) (F^(2^(t^796280))) P (t^b) (tower t 796270)⁻¹ (tower t 796200)⁻¹
        (tower t 796240)⁻¹ 1 (tower t 796160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^795900)) := by
  exact s.plane_of_control (D := T^(2^(t^795900)))
    (s.control base sc z (access s.big one left)) (one_mem_pow one)
    (symmetric_powers sym _) (left _)

end Summand

end Sketch
end BGT.Gap.Power.Rotations
