/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhNoSample

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A lower trace outside small spaces forces a lower spectral edge by rigidity. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def Spread (r : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∀ f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∀ u : Finset (Fin (finrank ℝ E)),
    u.card ≤ r → 1/8 ≤ ∑ i ∈ uᶜ, ⟪W (f i),f i⟫

variable {g θ τ : ℝ}

theorem Spread.lower (h : Spread r W) (c : Covariance W)
    (hard : Rigid s (fun i => op (B i)) r τ)
    (fix : Fixed s B W ε) (p : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (small : (finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g) < 1/8)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ Pᗮ < r ∧ ∀ x ∈ P, θ*‖x‖^2 ≤ ⟪W x,x⟫ := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp p pay nn tr
  refine ⟨axis f u,?_,fun _ hx => high_quad d (fun i hi' => (hi i hi').le) hx⟩
  have stable : Fixed s B (axis f u).starProjection τ := by
    intro i hi'
    have j := d.cut (X:=op (B i)) sep gp (fix i hi')
    rw [Fintype.card_fin] at j
    exact j.trans fit
  rcases hard (axis f u) stable with a|b
  · rw [axis_rank] at a
    rw [Fintype.card_fin] at lo
    have z := h f u a.le
    simp only [diag_entry d] at z
    have e := z.trans (sum_le_sum (fun i hi' => lo i (mem_compl.mp hi')))
    rw [sum_const,nsmul_eq_mul] at e
    have k := card_le_univ uᶜ
    rw [Fintype.card_fin] at k
    exact False.elim (small.not_ge (e.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k) (by positivity))))
  exact b

end

/-! The projection gap uses a single reserved interval of the clock. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem FieldData.spectral_room (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    (finrank ℝ E:ℝ)^2 * ((1/(32*(finrank ℝ E:ℝ)^2))⁻¹*clockAt t η k) ≤
      η*tower t 26278770 := by
  obtain ⟨a,b,_⟩ := z.test_room
  have j := z.big
  have h : 32*(finrank ℝ E:ℝ)^4 ≤ tower t 26268770 := by
    have m : 32 ≤ testScale t := by linarith
    refine (mul_le_mul m (pow_le_pow_left₀ (by positivity) b 4)
      (by positivity) (by linarith)).trans ?_
    rw [← pow_succ']
    exact tower_raise (by omega) (by decide) (by omega)
  have q := (z.later stop).2.1
  rw [clock_add,pow_one] at q
  refine le_trans ?_ q
  rw [one_div,inv_inv]
  linarith only [mul_le_mul_of_nonneg_left h (z.positive k).le]

theorem FieldData.spread_lower (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^70405000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k)) :
    ∃ H : Submodule ℝ E, finrank ℝ Hᗮ < t^70405000 ∧
      ∀ x ∈ H, 1/(32*(finrank ℝ E:ℝ))*‖x‖^2 ≤ ⟪W x,x⟫ := by
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine h.lower (n:=32*finrank ℝ E) c (z.rigid _ keep) fix (by positivity)
    (by positivity) ?_ ?_ (z.spectral_room stop)
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity : (32:ℝ)*finrank ℝ E ≠ 0)).ge
  field_simp
  linarith

end

/-! Three exceptional spaces still leave room for the rotated probes. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {d m h : ℕ}

theorem sample_fit (big : 120000000 ≤ t) (high : t^70479000 < d)
    (a : n ≤ t^70405000) (b : m ≤ t^70405000) (c : h*t^488 ≤ d) :
    (n+m+h)*t^2 ≤ d := by
  have p : 0 < t := by omega
  have l : t^70405000*t^3 ≤ d := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right p (by decide)).trans high.le
  have u := (Nat.mul_le_mul_right _ a).trans l
  have v := (Nat.mul_le_mul_right _ b).trans l
  have w := (Nat.mul_le_mul_left h (Nat.pow_le_pow_right p (by decide : 3 ≤ (488:ℕ)))).trans c
  rw [pow_succ t 2,← mul_assoc] at u v w
  have u' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans u
  have v' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans v
  have w' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans w
  rw [add_mul,add_mul]
  omega

theorem probe_headroom (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    64*(d:ℝ) ≤ tower (t^25) 3 := by
  rw [← Nat.cast_ofNat (n:=64) (R:=ℝ),← Nat.cast_mul]
  refine strong_dim (probe_large big) ?_ _ (by decide)
  rw [← pow_mul]
  exact (Nat.mul_le_mul (show 64 ≤ t by omega) dim).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end

/-! On the intersection of three large subspaces the sample has a quantitative lower bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {x : E}

omit [FiniteDimensional ℝ E] in
theorem lower_displacement {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (err : ⟪O x,x⟫ = d*(⟪W x,x⟫-⟪M x,x⟫))
    (h : ‖O x‖ ≤ 1/100000*‖x‖) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  by_cases nz : x = 0
  · simp [nz]
  have f := (real_inner_le_norm (O x) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := mul_le_mul_of_nonneg_left (real_inner_le_norm (M x) x) p.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at lo
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr nz)
  linarith only [lo,f,g,err,sq_nonneg ‖x‖]

theorem sample_lower {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (hx : x ∈ Q) (hc : x ∈ Cᗮ)
    (h : ‖O*Cᗮ.starProjection‖ ≤ 1/100000)
    (e : O = d • (Q.starProjection*(W-M)*Q.starProjection)) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  have l := ((O*Cᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hc] at l
  refine lower_displacement p lo ?_ l
  rw [e,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx,
    real_inner_smul_left,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    sub_apply,inner_sub_left]

end

/-! Control the codimension of the space on which a sample is visible. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {O : E →L[ℝ] E}

theorem FieldData.visible (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^70405000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k))
    (rk : finrank ℝ P ≤ t^70405000)
    (sym : O.toLinearMap.IsSymmetric)
    (sm : ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ))
    (eq : O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(W-M)*Pᗮ.starProjection)) :
    Visible t M := by
  have b := z.big
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  obtain ⟨H,dim,lo⟩ := z.spread_lower keep stop c h fix
  obtain ⟨C,a,g⟩ := discarded (by omega : 6000001 ≤ t) sym sm
  let F := Hᗮ ⊔ P ⊔ C
  refine ⟨Fᗮ,?_,fun x hx => ?_⟩
  · rw [orthogonal_orthogonal]
    have m := (add_rank_bound (Hᗮ ⊔ P) C).trans
      (Nat.add_le_add_right (add_rank_bound Hᗮ P) _)
    exact (Nat.mul_le_mul_right _ m).trans (sample_fit b z.high dim.le rk a)
  have le : Hᗮ ≤ F := le_sup_left.trans le_sup_left
  have hl := orthogonal_le le hx
  rw [orthogonal_orthogonal] at hl
  have hp := orthogonal_le (show P ≤ F from le_sup_right.trans le_sup_left) hx
  have hc := orthogonal_le (show C ≤ F from le_sup_right) hx
  exact (sample_lower p (lo _ hl) hp hc g eq).trans
    (mul_le_mul_of_nonneg_right (probe_headroom b z.dim) (norm_nonneg _))

end

/-! Only the error after compressing the output slot is charged to the sample. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem sample_error (P : Submodule ℝ E) (u₀ : Ω → Table M₀ D₀)
    (x : (Ω → D₀) → E) (dp : 0 < (finrank ℝ E:ℝ)) (tp : 6000001 ≤ t)
    (small : ‖sampled u₀ (Pᗮ.starProjection ∘ x) - raw (Pᗮ.starProjection ∘ x)‖^2 ≤
      ((finrank ℝ E:ℝ)*power t 516)⁻¹) :
    ∃ O : E →L[ℝ] E, O.toLinearMap.IsSymmetric ∧
      ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) ∧
      O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(mat (raw x)-mat (sampled u₀ x))*Pᗮ.starProjection) := by
  let y := Pᗮ.starProjection ∘ x
  refine ⟨(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y),?_,?_,?_⟩
  · intro z w
    have a : ⟪mat (raw y) z,w⟫ = ⟪z,mat (raw y) w⟫ := raw_symm _ z w
    have b : ⟪mat (sampled u₀ y) z,w⟫ = ⟪z,mat (sampled u₀ y) w⟫ := sample_symm _ _ z w
    change ⟪(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) z,w⟫ =
      ⟪z,(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) w⟫
    rw [real_inner_smul_left,real_inner_smul_right,map_sub,sub_apply,sub_apply,
      inner_sub_left,inner_sub_right,a,b]
  · rw [vec_smul,vec_mat,norm_smul,Real.norm_of_nonneg dp.le,norm_sub_rev,mul_pow]
    have h := power_pos tp 516
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (sq_nonneg _)) h.le).trans ?_
    exact le_of_eq (by field_simp)
  dsimp only [y]
  rw [← neg_sub, map_neg,projected_sample,map_sub,← neg_sub (mat (sampled u₀ x))
    (mat (raw x)),mul_neg,neg_mul]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
