/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Both

/-! The common exponent for arbitrary groups outside virtual nilpotence
and nonabelian finite simple groups through their Cayley diameter.
The coefficient and exponent are chosen before the group, the finite
generating set and the real radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u

/-- The two growth bounds and the short-series statement in one assertion. -/
structure Certificate (α c : ℝ) : Prop where
  positive : 0 < c
  series : ∀ {G : Type u} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ R : ℝ, 1 ≤ R → log ((ball A R).card:ℝ) ≤ c * (log R)^α →
      SeriesAt (ball A (R^(1/10:ℝ))) ⊤
  growth : ∀ {G : Type u} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ¬Group.IsVirtuallyNilpotent G → ∀ R : ℝ, 1 ≤ R →
      c * (log R)^α < log ((ball A R).card:ℝ)
  simple : ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    ∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      c * (log R)^α < log ((ball A R).card:ℝ)

variable {α c β R : ℝ}

theorem certified_two : Certificate.{u} 2 (1 / 10^223) where
  positive := by positivity
  series A top R hr cap := short_series_squared A top hr (by
    rwa [rpow_two,one_div,inv_mul_eq_div] at cap)
  growth A top nv R hr := by
    rw [rpow_two,one_div,inv_mul_eq_div]
    exact group_square A top nv hr
  simple A top na R hr endpt := by
    rw [rpow_two,one_div,inv_mul_eq_div]
    exact simple_square A top na hr endpt

theorem small_power {G : Type u} [Group G] [Nontrivial G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (hr : 1 ≤ R) (low : log R ≤ 1)
    (cp : 0 < c) (cs : c < 1/2) (bp : 0 < β) :
    c * (log R)^β < log ((ball A R).card:ℝ) := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right cp.le (rpow_le_one (log_nonneg hr) low bp.le)).trans_lt
    (cs.trans_le (h.trans (log_le_log (by norm_num) (ball_two top hr))))

/-- A certificate includes every smaller positive exponent with the same
coefficient if the latter is smaller than 1/2. -/
theorem Certificate.lower (h : Certificate.{u} α c) (cs : c < 1/2)
    (bp : 0 < β) (le : β ≤ α) : Certificate.{u} β c where
  positive := h.positive
  series := by
    intro G _ A top R hr cap
    rcases le_total 1 (log R) with large|low
    · exact h.series A top R hr (cap.trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le large le) h.positive.le))
    cases subsingleton_or_nontrivial G with
    | inl _ =>
      have e : (⊥ : Subgroup G) = ⊤ :=
        top_unique (fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim _ _))
      rw [← e]
      exact .start
    | inr _ => exact False.elim ((small_power A top hr low h.positive cs bp).not_ge cap)
  growth := by
    intro G _ A top nv R hr
    rcases le_total 1 (log R) with large|low
    · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le large le)
        h.positive.le).trans_lt (h.growth A top nv R hr)
    cases subsingleton_or_nontrivial G with
    | inl _ => exact False.elim (nv ⟨⊥,inferInstance,inferInstance⟩)
    | inr _ => exact small_power A top hr low h.positive cs bp
  simple := by
    intro G _ _ _ A top na R hr endpt
    rcases le_total 1 (log R) with large|low
    · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le large le)
        h.positive.le).trans_lt (h.simple A top na R hr endpt)
    exact small_power A top hr low h.positive cs bp

theorem certified_range (ha : 0 < α) (le : α ≤ 2) :
    Certificate.{u} α (1 / 10^223) := certified_two.lower (by norm_num) ha le

/-- The diameter inequality at any certified positive exponent. -/
theorem Certificate.diameter (h : Certificate.{u} α c) (ha : 0 < α)
    {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      (log (Nat.card G:ℝ) / c)^(1/α) := by
  let D := (SimpleGraph.mulCayley (A:Set G)).diam
  have cp := h.positive
  have m := log_natCast_nonneg (Nat.card G)
  by_cases z : D = 0
  · change log (D:ℝ) ≤ _
    rw [z,Nat.cast_zero,log_zero]
    exact rpow_nonneg (div_nonneg m cp.le) _
  have pos : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero z)
  have e := (h.simple A top na D pos le_rfl).le.trans (ball_le_order A D)
  have t := (le_div_iff₀ cp).mpr ((mul_comm _ _).le.trans e)
  have b := rpow_le_rpow (rpow_nonneg (log_nonneg pos) α) t (by positivity : 0 ≤ 1/α)
  rwa [← rpow_mul (log_nonneg pos),mul_one_div_cancel ha.ne',rpow_one] at b

end BGT.Gap.Power
