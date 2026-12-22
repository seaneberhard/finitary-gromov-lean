/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandEstimates
public import PowerGap.GapFilter
public import PowerGap.SieveLevels

/-! Obtain phase labels and an almost invariant plane from the absence of an earlier trace. -/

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

omit [Nontrivial E] in
theorem Summand.Parameters.control (s : Summand.Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (base : Rotations.splitAt e+20 ≤ b)
    (sc : ScalarList J K) (z : GapAt t e i Z J)
    (access : CoreAccess Z J (2^(t^852300)) (2^(t^852260)) C) :
    ArcControl E C J K (t^b) (tower t 852270)⁻¹ (tower t 852240)⁻¹ 1 := by
  have h := s.big
  have m := s.lo
  have walk := Summand.core_walk h s.hi
  have bud : CoreBudget E (arcThreshold t e) (tower t 852270)⁻¹ (tower t 852240)⁻¹
      (2^(t^852300)) (2^(t^852260)) (t^b) :=
    ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos h e).le,
      arcThreshold_small h (by omega),arcThreshold_few_at base h (by omega) s.high,
      inv_nonneg.mpr (tower_pos _ _).le,Summand.core_room h,s.fraction.1,
      walk.trans (power_one h _),inv_nonneg.mpr (tower_pos _ _).le,
      Summand.core_many h s.hi⟩
  refine ⟨sc,⟨Z,_,_,_,_,access,z,bud⟩,by norm_num,le_rfl,s.basic.1,?_⟩
  have u := s.fraction.2
  unfold power at u
  unfold dR
  linarith only [u,Nat.cast_nonneg (α := ℝ) (t^b)]

theorem Summand.Parameters.plane (s : Summand.Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (arc : ArcControl E C J K (t^b) (tower t 852270)⁻¹ (tower t 852240)⁻¹ 1)
    (conjugates : ∀ j ≤ 2^(t^852260), ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (left : ∀ V ∈ D, J*op V = op V*J)
    (letter : D ⊆ C)
    (diff : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ C)
    (pair : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ S)
    (bracket : ∀ U ∈ D, ∀ V ∈ D, (V*U)⁻¹*(U*V) ∈ S) :
    ∃ P : Submodule ℝ E,
      PlaneBounds J K D S C P (t^b) (tower t 852270)⁻¹ (tower t 852200)⁻¹
        (tower t 852240)⁻¹ 1 (tower t 852160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^851900)) := by
  have h := s.big
  obtain ⟨P,p⟩ := arc.plane conjugates (Summand.core_many h s.hi) (invPower_pos h 3000005)
    (invPower_one h _) s.cut.1 s.cut.2.1 s.cut.2.2
  refine ⟨P,arc,p,left,letter,diff,pair,bracket,inv_nonneg.mpr (tower_pos _ _).le,
    (invPower_pos (by exact h.trans (Nat.le_self_pow (by decide : 3000001 ≠ 0) _)) _).le,
    inv_nonneg.mpr (tower_pos _ _).le,s.basic.2,?_⟩
  have u := tower_fraction h (by decide : 3 < 852160) (by decide : 851900 < 852160)
    (tower_up h 3 (by decide) (by norm_num : (8:ℝ) ≤ 80000))
  have v := tower_fraction h (by decide : 3 < 852200) (by decide : 851900 < 852200)
    (tower_up h 3 (by decide) (by norm_num : (2:ℝ) ≤ 80000))
  change _ ≤ (tower t 851900)⁻¹
  linarith only [u,v]

end Sketch
end BGT.Gap.Power.Rotations
