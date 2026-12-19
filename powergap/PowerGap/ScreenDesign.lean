/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenBudget
public import PowerGap.LocalPowers

/-! Read both prefixes from one sample, retaining a finer first-moment estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1200000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]
  {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)] {i h q : ℕ} {big : 600001 ≤ t}
  {s : Finset A₀} {T : A₀ → Rot E}

theorem Design.shielded (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    {τ : ℕ} (cut : τ ≤ 64010) (ok : t^(190660+τ) ≤ finrank ℝ E)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X) (cz : Commute J Z) :
    ∃ U ∈ (relatives s T)^(2*q), Commute J (op U) ∧
      Meets 1 (2*(power t τ)⁻¹) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) ∧
      StepMeets (t^(powerLength t (finrank ℝ E))) (2*(power t 1)⁻¹)
        (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) ∧
      StepMeets (t^(powerLength t (finrank ℝ E))) (2*(power t 1)⁻¹)
        (momentsOf J (spun Z U) X) (momentsOf J X (spun Z U)) := by
  obtain ⟨P,p⟩ := shield Q (units4 J K)
  obtain ⟨u,hu,k,l,r⟩ := shielded_joint big cut ok a.dim a.rank d.rank d.moments d.sym a.units p x z
  have c : Commute J (op u.2) := (atom_central a d hu).1
  have j := scalar_skew (scalar_cases a.units).1
  have y := commute_spun c j cz
  obtain ⟨ep,cost,fee⟩ := screen_budget big a.rank d.rank
  refine ⟨u.2,atom_word a d hu,c,k.meets a.units cx y,
    screened_meets a.units p.bound p.trace ep x z cx y l cost fee,?_⟩
  have v := commute_adj c j
  rw [adj_op_inv] at v
  have w := screened_meets a.units p.bound p.trace ep z x cz (commute_spun v j cx) r cost fee
  rw [← moments_spin a.units c Z (spun X u.2⁻¹),← moments_spin a.units c (spun X u.2⁻¹) Z,
    spun_cancel] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
