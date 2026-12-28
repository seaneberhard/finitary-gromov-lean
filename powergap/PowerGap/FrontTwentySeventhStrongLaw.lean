/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwirlShield
public import PowerGap.FrontJoinedLaw

/-! A more accurate average for the short words and one spectral cut for both errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def earlySteps (t d : ℕ) :=
  heightN t 25750000*(t^27187999*d^2+0+1)

def earlyErr (t : ℕ) := (tower t 25750000)⁻¹

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem early_length {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^71300000) (n q : ℕ) :
    heightN t 150000*n*q * earlySteps t d ≤ heightN t 25850000*n*q := by
  have h : t^27187999*d^2+0+1 ≤ heightN t 25750000 :=
    le_trans (Nat.le_mul_of_pos_left _ (height_pos t 40000))
      ((side_steps big dim).trans (height_le big (by decide)))
  have e : earlySteps t d ≤ heightN t 25751000 := by
    refine (Nat.mul_le_mul_left (heightN t 25750000) h).trans ?_
    rw [← sq]
    exact height_raise big (by decide) (by omega)
  rw [show heightN t 150000*n*q*earlySteps t d=heightN t 150000*earlySteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul (height_le big (by decide : 150000 ≤ 25751000)) e).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem early_law (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (one : 1 ∈ D) (n q : ℕ) :
    ∃ μ, LawWords μ D (heightN t 25850000*n*q) ∧
      μ.Compares (D^(heightN t 150000*n*q)) (earlyErr t) (earlyErr t) (earlyErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 25750000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 25750000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=earlySteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t 150000*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (early_length big dim n q)) v

section
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {d : ℕ}

theorem early_accuracy (big : 120000000 ≤ t) :
    2*earlyErr t+(1+earlyErr t)*(2*earlyErr t)+2*earlyErr t ≤ 8*earlyErr t := by
  have a : earlyErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ earlyErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

theorem broad_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(24*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (24:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(24*sideErr t))=
    (24*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

theorem precise_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*earlyErr t)) ≤ (tower t 25650000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*earlyErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*earlyErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 25650000 ≤ 25650000))
  unfold earlyErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  have q := k.trans (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by decide : 20000 ≤ 25650000)) 2)
  exact (mul_le_mul_of_nonneg_right q (inv_pos.mpr (tower_pos t 25750000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end

omit [DecidableEq (Rot E)] in
theorem screen_twice (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a)
    (fine : Fixed T id (μ.mean (tilted Q)) η) (cost : dR E^2*(δ⁻¹*η) ≤ b) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a ∧ Fixed T id P.starProjection b := by
  obtain ⟨f,v,h⟩ := exists_diagonal (tilted_symmetric μ Q)
  have tr := trace_tilt_mean Q μ
  rw [realTr_basis f] at tr
  simp only [diag_entry h] at tr
  have nn (i) : 0 ≤ v i := by
    rw [← diag_entry h,real_inner_comm]
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun j hj => mul_nonneg (μ.pos j hj) (sq_nonneg _)
  obtain ⟨u,s,c,l⟩ := slice_gap gp (by rw [Fintype.card_fin];exact fit) nn tr
  refine ⟨(axis f u)ᗮ,⟨?_,fun N e => upper_comm h c gp e,lower_cut h c gp l⟩,
    fixed_orthogonal ?_,fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  · intro X x
    have w := h.cut (X:=op X) c gp (fix _ x)
    rw [Fintype.card_fin] at w
    exact w.trans room
  intro X x
  have w := h.cut (X:=op X) c gp (fine _ x)
  rw [Fintype.card_fin] at w
  exact w.trans cost

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
