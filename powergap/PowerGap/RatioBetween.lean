/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRemark

/-! Uniform relative growth between arbitrary real radii, with the outer radius allowed to equal the original Cayley diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {F : Type} [Group F]
  {α β c R : ℝ} {n : ℕ}

variable {r z : ℝ}

namespace RelativeCertificate
variable (h : RelativeCertificate.{u} α c)
include h

theorem growth_between (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (nv : ¬ Group.IsVirtuallyNilpotent G) (hr : 1 ≤ r) (hR : 2*r ≤ R) :
    c*(log (R/r))^α < between A r R := by
  have p : 0 < r := by linarith
  have big := (le_div_iff₀ p).mpr hR
  exact (h.growth _ (gen_ball A top hr) nv big).trans_le (remark_ratio A hr (by linarith))

theorem simple_between [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (hr : 1 ≤ r) (hR : 2*r < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    c*(log (R/r))^α < between A r R := by
  have p : 0 < r := by linarith
  have big := (lt_div_iff₀ p).mpr hR
  apply lt_of_not_ge
  intro cap
  have im := (remark_ratio A hr (by linarith : 0 ≤ R)).trans cap
  have cover := (h.small _ (gen_ball A top hr) big.le im).series.simple na rfl
  have z : 0 ≤ (witness (R/r):ℝ) := Nat.cast_nonneg _
  have bd := diam_of_cover A (mul_nonneg p.le z) (fun x => remark_ball A hr z (cover x))
  have cost := (lt_div_iff₀ p).mp (witness_lt big)
  rw [mul_comm] at cost
  exact cost.not_ge (endpt.trans bd)

theorem diameter [Finite G] [IsSimpleGroup G] (hp : 0 < α) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (log ((Nat.card G:ℝ)/(marking A).card) / c)^(1/α) := by
  classical
  let D := (SimpleGraph.mulCayley (A:Set G)).diam
  let := Fintype.ofFinite G
  have ms : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  have b : logRatio A D ≤ log ((Nat.card G:ℝ)/(marking A).card) := by
    rw [Nat.card_eq_fintype_card]
    exact log_le_log (div_pos (ball_pos _ _) ms)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) ms.le)
  have e := (h.simple A top na big le_rfl).trans_le b
  have t := (lt_div_iff₀ h.positive).mpr ((mul_comm _ _).le.trans_lt e)
  have z := log_nonneg (by linarith only [big] : 1 ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ))
  have u := rpow_lt_rpow (rpow_nonneg z α) t (by positivity : 0 < 1/α)
  rwa [← rpow_mul z,mul_one_div_cancel hp.ne',rpow_one] at u

end RelativeCertificate

end BGT.Gap.Power.Ratio
