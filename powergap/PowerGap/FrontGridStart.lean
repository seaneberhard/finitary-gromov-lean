/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakLight
public import PowerGap.DiscOrders
public import PowerGap.DiscGood

/-! Use the two initial traces on the two orders of the commutator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}


theorem grid_mixed [Nontrivial E] (s : ScalarList J K) (u : Commute J (op U))
    (x : TwoTraces J X) :
    MixedStart (startGrid J X U) true ∧ MixedStart (endGrid J X U) false := by
  refine ⟨⟨start_init s _ _,?_⟩,⟨end_init s _ _,?_⟩⟩
  · rintro (_|_|m)
    · rw [start_col,traces_first]
      exact x.1
    · exact start_bound s _ _ _ _
    exact start_bound s _ _ _ _
  rintro (_|_|m)
  · rw [end_col_norm s u,traces_first]
    exact x.1
  · rw [end_col_norm s u]
    exact x.2
  exact end_bound s _ _ _ _

theorem grid_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E)
    (s : ScalarList J K) (u : Commute J (op U)) (x : TwoTraces J X)
    (pay : (t:ℝ)^20*c ≤ (↑(t^(k+6):ℕ):ℝ))
    (ch : Charge (t^(k+6)) c (ordered (t^(k+6)) (startGrid J X U) (endGrid J X U))) :
    LightAt ⁅X,U⁆ t k := by
  have big : 6000001 ≤ t := le_trans (by decide) g.large
  have p : 12 ≤ t^(k+6) := (le_trans (by decide) big).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨ρ,a,b,e,z,d⟩ := return_scale big h₀ 1 (by decide)
  rw [Nat.cast_one,div_one] at d
  have w : WaveGrid (t^(k+6)) (t^(k+3)) (t^2) (t^k) ρ :=
    ⟨by positivity,Nat.pow_le_pow_right (by omega) (by omega),a,b,e,d⟩
  obtain ⟨A,f,o⟩ := ch
  refine w.light g (pow_add _ _ _) _ l A f pay ?_
  intro i hi
  obtain ⟨y,r⟩ := grid_mixed s u x
  exact ⟨(o i hi).1,fun v => good_signal p (start_bound s _ _) (end_bound s _ _)
    y r (start_row _ _ _) a b z (phase_norm w.size _) ((o i hi).2 v)⟩

end Front
end BGT.Gap.Power.Rotations
