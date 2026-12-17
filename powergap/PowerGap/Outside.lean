/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Alternative

/-! Uniform growth outside the case of an infinite finitely generated
perfect normal subgroup. The soluble quotients in the residual hypothesis
need not be finite, and their derived lengths can be unbounded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Subgroup
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] {R : ℝ}

/-- The obstruction is stated with finite generation. It is enough to
exclude perfect terms of the derived series itself. -/
theorem growth_without_term (A : Finset G) (top : Subgroup.closure (A : Set G) = ⊤)
    (nv : ¬Group.IsVirtuallyNilpotent G) (no : ∀ i, ¬PerfectTerm G i) (big : 1 ≤ R) :
    exp (R^(1/22:ℝ) / 6) < ((ball A R).card:ℝ) := by
  have pos : (1:ℝ) ≤ (ball A R).card := by
    exact_mod_cast (show 1 ≤ (ball A R).card from (by decide : (1:ℕ) ≤ 2).trans
      (size_at_least_two A top nv big))
  have b := (growth_or_perfect A top nv big).resolve_right (no _)
  apply (lt_log_iff_exp_lt (zero_lt_one.trans_le pos)).mp
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm]
  apply lt_of_pow_lt_pow_left₀ 22 (mul_nonneg (by norm_num) (log_nonneg pos))
  have eq := rpow_inv_natCast_pow (zero_le_one.trans big) (show (22:ℕ) ≠ 0 by decide)
  norm_num at eq
  rw [eq,mul_pow]
  exact b

/-- A one-ball estimate, with all constants independent of the group and
marking. -/
theorem growth_outside (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (no : ∀ P : Subgroup G, P.Normal → Group.FG P → Group.IsPerfect P → Finite P)
    (big : 1 ≤ R) :
    exp (R^(1/22:ℝ) / 6) < ((ball A R).card:ℝ) := by
  refine growth_without_term A top nv ?_ big
  intro i h
  exact (not_finite_iff_infinite.mpr h.infinite)
    (no (Subgroup.derivedSeries G i) inferInstance h.fg h.perfect)

/-- Every nonidentity element can be separated from 1 by a soluble
quotient. This is the unrestricted notion of residual solubility. -/
def ResiduallySoluble (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ N : Subgroup G, ∃ _ : N.Normal, x ∉ N ∧ Group.IsSolvable (G ⧸ N)

theorem perfect_inside {P : Subgroup G} (h : Group.IsPerfect P) (i : ℕ) :
    P ≤ Subgroup.derivedSeries G i := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    exact (Subgroup.isPerfect_iff.mp h).ge.trans (commutator_mono ih ih)

theorem ResiduallySoluble.perfect (rs : ResiduallySoluble G)
    {P : Subgroup G} (h : Group.IsPerfect P) : P = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply Subgroup.mem_bot.mpr
  by_contra ne
  obtain ⟨N,_,out,sol⟩ := rs x ne
  obtain ⟨i,e⟩ := Group.IsSolvable.solvable (G := G ⧸ N)
  have le : Subgroup.derivedSeries G i ≤ N := by
    have a := Subgroup.map_derivedSeries_le_derivedSeries (QuotientGroup.mk' N) i
    rw [e,le_bot_iff,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at a
    exact a
  exact out (le (perfect_inside h i hx))

theorem growth_residually_soluble (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (rs : ResiduallySoluble G) (big : 1 ≤ R) :
    exp (R^(1/22:ℝ) / 6) < ((ball A R).card:ℝ) := by
  refine growth_outside A top nv ?_ big
  intro P _ _ perfect
  rw [rs.perfect perfect]
  infer_instance

end BGT.Gap.Power
