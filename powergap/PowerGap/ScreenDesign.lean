/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscWords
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
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]
  {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
  {s : Finset A₀} {T : A₀ → Rot E}

theorem Design.shielded (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    {τ : ℕ} (cut : τ ≤ 740000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X) (cz : Commute J Z) :
    ∃ U ∈ (relatives s T)^(2*q), Commute J (op U) ∧
      Meets 1 (2*(power t τ)⁻¹) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) ∧
      Disc.Certified (t^((powerLength t (finrank ℝ E))+6)) (t^(powerLength t (finrank ℝ E)))
        (t^(Disc.prefixDegree (powerLength t (finrank ℝ E))))
        (t^(Disc.excessDegree t (finrank ℝ E) (powerLength t (finrank ℝ E)))) (2*(power t 1)⁻¹)
        (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  obtain ⟨P,p⟩ := shield Q (units4 J K)
  obtain ⟨u,hu,k,l,r⟩ := shielded_joint big cut ok a.dim a.rank d.rank d.moments d.sym a.units p x z
  have c : Commute J (op u.2) := (atom_central a d hu).1
  have j := scalar_skew (scalar_cases a.units).1
  have y := commute_spun c j cz
  obtain ⟨ep,cost,fee⟩ := screen_budget big a.rank d.rank
  have window := Disc.window_powers (m := powerLength t (finrank ℝ E)) big
    (by have := powerLength_lo t (finrank ℝ E); omega)
    (by have := powerLength_hi t (finrank ℝ E); omega) ep cost
  have small : 2*(power t 1)⁻¹ ≤ 1/1000 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
    linarith only [power_big big 1 (by decide)]
  have save : t^2850000 ≤ finrank ℝ E →
      (↑(t^570000:ℕ):ℝ)*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
    intro dim
    have rank : finrank ℝ Q ≤ t^2260000 := d.rank.trans
      (Nat.pow_le_pow_right (by omega) ((splitSize_hi _ _).trans (by decide)))
    exact Disc.direct_excess_rank big dim rank
  have ex := window.rank_excess big ((powerLength_hi _ _).trans (by decide)) ep save
  exact ⟨u.2,atom_word a d hu,c,k.meets a.units cx y,
    Disc.certify window p.bound p.trace ep a.units x z cx cz c l r (Disc.within_tol big) cost fee small ex⟩

end Sketch
end BGT.Gap.Power.Rotations
