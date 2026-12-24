/- Lean proofs for the group growth gap, 23 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioBetween

/-! The two relative diameter bounds. The first uses the marked unit ball,
the second the supplied generating set. The last theorem compares the
bound with every positive power of the relative size, uniformly in the
group and marking. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Real

universe u
variable {G : Type u} [Group G] [Finite G] {α c : ℝ}

private theorem unit_ratio (A : Finset G) :
    1 ≤ (Nat.card G:ℝ)/(marking A).card := by
  let := Fintype.ofFinite G
  have ms : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  rw [one_le_div ms,Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (card_le_univ _)

private theorem all_sizes {D b : ℝ} (hit : 2 < D → log D < b) :
    D ≤ max 2 (exp b) := by
  rcases le_or_gt D 2 with small|big
  · exact le_max_of_le_left small
  exact le_max_of_le_right ((log_lt_iff_lt_exp (by linarith : 0 < D)).mp (hit big)).le

/-- Explicit cutoff for comparison with a power of the relative size. -/
theorem subpower_bound (ha : 1 < α) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 1 ≤ X →
      max 2 (exp ((log X / c)^(1/α))) ≤ max C (X^ε) := by
  let a := 1/α
  have ha' : 0 < a := by unfold a; positivity
  have hb : 0 < 1-a := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (zero_lt_one.trans ha)).mpr (by simpa using ha)
  let L := ((1/c)^a/ε)^(1/(1-a))
  have pos : 0 < (1/c)^a/ε := by positivity
  have lp : 0 < L := rpow_pos_of_pos pos _
  let C := max 2 (exp ((L / c)^a))
  have two : 2 ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) two,?_⟩
  intro X one
  have xp : 0 < X := zero_lt_one.trans_le one
  have ll := log_nonneg one
  refine max_le (two.trans (le_max_left _ _)) ?_
  rcases le_or_gt (log X) L with small|large
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    exact exp_le_exp.mpr (rpow_le_rpow (div_nonneg ll hc.le)
      (div_le_div_of_nonneg_right small hc.le) ha'.le)
  have high := rpow_le_rpow lp.le large.le hb.le
  unfold L at high
  rw [← rpow_mul pos.le,one_div_mul_cancel hb.ne',rpow_one] at high
  refine le_max_of_le_right ?_
  rw [rpow_def_of_pos xp]
  apply exp_le_exp.mpr
  change (log X/c)^a ≤ log X*ε
  calc
    _ = (1/c)^a * (log X)^a := by
      rw [← Real.mul_rpow (by positivity : (0:ℝ) ≤ 1/c) ll]
      congr 1
      ring
    _ ≤ (log X)^(1-a)*ε*(log X)^a :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp high) (rpow_nonneg ll _)
    _ = _ := by
      rw [mul_right_comm,← rpow_add (lp.trans large),sub_add_cancel,rpow_one]

namespace RelativeCertificate
variable [IsSimpleGroup G]
variable (h : RelativeCertificate.{u} α c)
include h

/-- For diameter above two, with the original generating set in the denominator. -/
theorem diameter_generators (hp : 0 < α) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (log ((Nat.card G:ℝ)/A.card) / c)^(1/α) := by
  have ap : 0 < (A.card:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! z
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    simp [emp] at top
  have le : (A.card:ℝ) ≤ (marking A).card := Nat.cast_le.mpr (card_le_card (mark_sub A))
  have one := unit_ratio A
  refine (h.diameter hp A top na big).trans_le
    (rpow_le_rpow (div_nonneg (log_nonneg one) h.positive.le) ?_ (by positivity))
  exact div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le one)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ap le)) h.positive.le

/-- All diameters, including the sharp small-diameter cutoff. -/
theorem diameter_all (hp : 0 < α) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      max 2 (exp ((log ((Nat.card G:ℝ)/(marking A).card) / c)^(1/α))) :=
  all_sizes (h.diameter hp A top na)

/-- All diameters with the original generating set. -/
theorem diameter_generators_all (hp : 0 < α) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      max 2 (exp ((log ((Nat.card G:ℝ)/A.card) / c)^(1/α))) :=
  all_sizes (h.diameter_generators hp A top na)

/-- The relative bound of Breuillard and Tointon, Corollary 1.4. -/
theorem diameter_subpower (ha : 1 < α) {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ {F : Type u} [Group F] [Finite F] [IsSimpleGroup F]
      (A : Finset F), Subgroup.closure (A:Set F) = ⊤ → ¬ IsMulCommutative F →
      ((SimpleGraph.mulCayley (A:Set F)).diam:ℝ) ≤ max C (((Nat.card F:ℝ)/(marking A).card)^ε) := by
  obtain ⟨C,pos,bound⟩ := subpower_bound ha h.positive he
  exact ⟨C,pos,fun A top na =>
    (h.diameter_all (zero_lt_one.trans ha) A top na).trans (bound _ (unit_ratio A))⟩

end RelativeCertificate
end BGT.Gap.Power.Ratio
