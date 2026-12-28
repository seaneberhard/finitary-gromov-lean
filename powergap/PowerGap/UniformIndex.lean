/- Growth project. Express the diameter estimate using only the index.
   Apache-2.0. -/
module
public import PowerGap.UniformBelow

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power Finset Real
open scoped Pointwise
set_option maxHeartbeats 500000
universe w

def lowerRadius (y : ℝ) : ℝ := exp ((max 1 y)^(1/4:ℝ))

theorem radius_mono : Monotone lowerRadius := by
  intro x y e
  exact exp_le_exp.mpr (rpow_le_rpow (by positivity)
    (max_le_max le_rfl e) (by norm_num))

theorem radius_reaches (z : ℝ) : ∃ x, z ≤ lowerRadius x := by
  let b := max 1 z
  have h : 1 ≤ b := le_max_left _ _
  have l := log_nonneg h
  refine ⟨(log b)^(4:ℝ), (le_max_right (1:ℝ) z).trans ?_⟩
  change b ≤ _
  refine (exp_log (show 0 < b by linarith only [h])).symm.le.trans (exp_le_exp.mpr ?_)
  have a := rpow_le_rpow (rpow_nonneg l 4) (le_max_right (1:ℝ) ((log b)^(4:ℝ)))
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_mul l,show (4:ℝ)*(1/4) = 1 by norm_num,rpow_one] at a
  exact a

structure DiameterRate (ρ : ℝ → ℝ) (Y : ℝ) : Prop where
  threshold : 1 ≤ Y
  positive : ∀ y, 0 < ρ y
  small : ∀ y, ρ y ≤ 1/12
  decreasing : Antitone ρ
  vanishing : ∀ δ : ℝ, 0 < δ → ∃ x, ∀ y ≥ x, ρ y < δ
  relative : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬IsMulCommutative G →
    ∀ r : ℝ, 1 ≤ r → ∀ y : ℝ, Y ≤ y → log ((Nat.card G:ℝ)/(ball A r).card) ≤ y →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < r * exp (y^(1/4+ρ y))

theorem DiameterRate.marked {ρ : ℝ → ℝ} {Y : ℝ} (s : DiameterRate.{w} ρ Y)
    {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬IsMulCommutative G)
    (r : ℝ) (hr : 1 ≤ r) :
    let y := max Y (log ((Nat.card G:ℝ)/(ball A r).card))
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < r * exp (y^(1/4+ρ y)) :=
  s.relative A top na r hr _ (le_max_left _ _) (le_max_right _ _)

theorem DiameterRate.diameter {ρ : ℝ → ℝ} {Y : ℝ} (s : DiameterRate.{w} ρ Y)
    {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬IsMulCommutative G) :
    let y := log ((Nat.card G:ℝ)/A.card)
    Y ≤ y → ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) < exp (y^(1/4+ρ y)) := by
  classical
  intro y hy
  have ap : 0 < (A.card:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! z
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    simp [emp] at top
  have sub : A ⊆ ball A 1 := by simpa [ball] using mark_sub A
  have l : log ((Nat.card G:ℝ)/(ball A 1).card) ≤ y :=
    log_le_log (div_pos (Nat.cast_pos.mpr Nat.card_pos) (ball_pos _ _))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ap (Nat.cast_le.mpr (card_le_card sub)))
  simpa only [one_mul] using s.relative A top na 1 le_rfl _ hy l

theorem inverse_cost {x : ℝ} (h : x ≤ 1) (p : 0 ≤ x) :
    1/(4-x) ≤ 1/4+x/12 := by
  rw [div_le_iff₀ (by linarith : 0 < 4-x)]
  nlinarith only [mul_nonneg p (sub_nonneg.mpr h)]

theorem SharedRate.inverse {ε : ℝ → ℝ} {T : ℝ} (s : SharedRate.{w} ε T) :
    ∃ Y, DiameterRate.{w} (fun y => ε (lowerRadius y)/12) Y := by
  obtain ⟨x,h⟩ := radius_reaches T
  refine ⟨max 1 x,le_max_left _ _,fun y => div_pos (s.positive _) (by norm_num),
    fun _ => div_le_div_of_nonneg_right (s.small _) (by norm_num),?_,?_,?_⟩
  · intro a b ab
    exact div_le_div_of_nonneg_right (s.decreasing (radius_mono ab)) (by norm_num)
  · intro δ p
    obtain ⟨z,w⟩ := s.vanishing (δ*12) (by positivity)
    obtain ⟨v,l⟩ := radius_reaches z
    exact ⟨v,fun y le => (div_lt_iff₀ (by norm_num : (0:ℝ) < 12)).mpr
      (w _ (l.trans (radius_mono le)))⟩
  intro G _ _ _ A top na r hr y hy upper
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr
  rw [mul_comm r,← div_lt_iff₀ rp]
  have one := (le_max_left _ _).trans hy
  by_cases e : D/r < lowerRadius y
  · refine e.trans_le ?_
    unfold lowerRadius
    rw [max_eq_right one]
    exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le one
      (le_add_of_nonneg_right (div_nonneg (s.positive _).le (by norm_num))))
  have d := le_of_not_gt e
  have a : T ≤ D/r := h.trans ((radius_mono ((le_max_right _ _).trans hy)).trans d)
  have dp := lt_of_lt_of_le ((by norm_num : (0:ℝ) < 2).trans s.threshold) a
  have hp : 0 < 4-ε (D/r) := by linarith only [s.small (D/r)]
  obtain ⟨t,ht,b⟩ := s.bound _ a
  have e := b.simple_relative A top na r D hr ht le_rfl
  have smaller : Ratio.between A r D ≤ y := by
    let := Fintype.ofFinite G
    refine le_trans ?_ upper
    rw [Nat.card_eq_fintype_card]
    exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (ball_pos A r).le)
  have z := log_nonneg (show 1 ≤ D/r from (by norm_num : (1:ℝ) ≤ 2).trans (s.threshold.le.trans a))
  have u := rpow_lt_rpow (rpow_nonneg z _) (e.trans_le smaller)
    (by positivity : 0 < 1/(4-ε (D/r)))
  rw [← rpow_mul z,mul_one_div_cancel hp.ne',rpow_one] at u
  apply (log_lt_iff_lt_exp dp).mp
  refine u.trans_le (rpow_le_rpow_of_exponent_le one ?_)
  exact (inverse_cost (s.small (D/r)) (s.positive (D/r)).le).trans
    (by gcongr; exact s.decreasing d)

theorem relative_diameter_limit (all : ∀ α : ℝ, α < 4 → Entire.{w} α) :
    ∃ (ρ : ℝ → ℝ) (Y : ℝ), DiameterRate.{w} ρ Y := by
  obtain ⟨_,_,s⟩ := shared_rate_of_intervals all
  exact ⟨_,s.inverse⟩

end Growth.Uniform
end
