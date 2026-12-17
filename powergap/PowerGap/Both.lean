/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LogSquare
public import PowerGap.Metric
public import PowerGap.Radii

/-! Uniform growth through the diameter of a nonabelian finite simple group
and in every group outside virtual nilpotence. Both conclusions use the
same theorem common_square. The word radius is real. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {R v : ℝ}

theorem square_room (big : 1 ≤ R) (high : 10^220 ≤ log R) :
    2 ≤ ⌊tenth R⌋₊ ∧ 50*(⌊2*square R⌋₊+1)^3*⌊tenth R⌋₊ ≤ ⌊R⌋₊ := by
  have pos := zero_lt_one.trans_le big
  have p : 0 < tenth R := zero_lt_one.trans_le (tenth_one big)
  have g : 2 ≤ tenth R := by
    rw [← log_le_log_iff (by norm_num) p,tenth_log big]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨Nat.le_floor (by simpa using g),Nat.le_floor ?_⟩
  have l := log_nonneg big
  have b : log R ≤ 8 * (R ^ (1/8:ℝ)) := by
    have k := log_le_sub_one_of_pos (rpow_pos_of_pos pos (1/8:ℝ))
    rw [log_rpow pos] at k
    linarith
  have m : (⌊2*square R⌋₊:ℝ) + 1 ≤ (log R)^2 / 1000 := by
    have h := Nat.floor_le (by unfold square; positivity : 0 ≤ 2*square R)
    unfold square at *
    linarith only [h,pow_le_pow_left₀ (by norm_num) high 2]
  have e : (⌊2*square R⌋₊:ℝ) + 1 ≤ R^(1/4:ℝ) / 10 := by
    have t := pow_le_pow_left₀ l b 2
    rw [mul_pow,← rpow_mul_natCast pos.le,show (1/8:ℝ)*(2:ℕ) = 1/4 by norm_num] at t
    linarith only [t,m,rpow_nonneg pos.le (1/4:ℝ)]
  push_cast
  calc
    _ ≤ 50 * (R^(1/4:ℝ)/10)^3 * tenth R :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 3)
        (by norm_num)) (Nat.floor_le p.le) (by positivity) (by positivity)
    _ = R ^ (17/20:ℝ) / 20 := by
      unfold tenth
      rw [div_pow,← rpow_mul_natCast pos.le,
        show (17/20:ℝ) = (1/4:ℝ)*(3:ℕ)+1/10 by norm_num,rpow_add pos]
      ring
    _ ≤ R := by linarith [rpow_le_self_of_one_le big (by norm_num : (17/20:ℝ) ≤ 1)]

/-- Absolute version deduced via the common short series. -/
theorem group_square (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (nv : ¬Group.IsVirtuallyNilpotent G) (big : 1 ≤ R) :
    (log R)^2 / 10^223 < log ((ball A R).card:ℝ) := by
  apply (lt_log_iff_exp_lt (ball_pos A R)).mpr
  rcases le_total (log R) (10^220) with lo|hi
  · exact ((square_small big lo).trans (tenth_le big)).trans_lt (ball_linear A top nv)
  obtain ⟨low,room⟩ := square_room big hi
  exact lt_of_not_ge (fun cap => nv ((common_square big).virtual A top cap low room))

/-- Any improvement to the common structural criterion gives the same
improvement for simple groups, including at the diameter. -/
theorem Common.through_diameter [IsSimpleGroup G] (test : Common ⌊R⌋₊ ⌊tenth R⌋₊ v)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (na : ¬ IsMulCommutative G) (large : 1 < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    v < log ((ball A R).card:ℝ) := by
  apply (lt_log_iff_exp_lt (ball_pos A R)).mpr
  by_contra! cap
  have h := test.simple A top na cap
  have bd := diam_of_cover A (Nat.cast_nonneg _) h
  exact (tenth_lt large).not_ge ((endpt.trans bd).trans
    (Nat.floor_le (zero_le_one.trans (tenth_one large.le))))

theorem simple_square [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (big : 1 ≤ R) (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    (log R)^2 / 10^223 < log ((ball A R).card:ℝ) := by
  rcases eq_or_lt_of_le big with eq|lt
  · subst R
    rw [log_one,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact log_pos ((by norm_num : (1:ℝ) < 2).trans_le (ball_two top le_rfl))
  exact (common_square big).through_diameter A top na lt endpt

theorem simple_diameter [Finite G] [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      10^112 * √(log (Nat.card G:ℝ)) := by
  let D := (SimpleGraph.mulCayley (A:Set G)).diam
  have m := log_natCast_nonneg (Nat.card G)
  by_cases z : D = 0
  · change log (D:ℝ) ≤ _
    rw [z,Nat.cast_zero,log_zero]
    positivity
  have pos : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero z)
  have e := (simple_square A top na pos le_rfl).le.trans (ball_le_order A D)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt m]
  linarith only [e,m]

end BGT.Gap.Power
