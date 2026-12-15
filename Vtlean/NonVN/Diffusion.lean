import Vtlean.NonVN.BandConstruction

/-!
# Producing a low-drift vector by lazy diffusion

A spectral gap for the ratio of squared drift to energy forces
geometric convergence to an invariant vector. This gives an elementary
variational substitute for the infinite-dimensional spectral theorem.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology

namespace Rotation
variable (a : Rotation G E) {η : ℝ}

def D (S : Finset G) : E →L[ℝ] E := 1 - a.step S
def dirichlet (S : Finset G) (v : E) := ⟪v,a.D S v⟫
def halfWalk (S : Finset G) : E →L[ℝ] E := 1 - (1/2:ℝ) • a.D S

theorem D_apply (S : Finset G) (v : E) : a.D S v = v-a.step S v := rfl

theorem D_pair (h : Marking S) (w z : E) : ⟪w,a.D S z⟫ = ⟪a.D S w,z⟫ := by
  rw [a.D_apply,a.D_apply,inner_sub_left,inner_sub_right,a.step_pair h]

theorem dirichlet_nonneg (h : Marking S) (v : E) : 0 ≤ a.dirichlet S v := by
  have hi : 0 ≤ avg S (fun t => ‖a.delta v t‖^2) := avg_nonneg (fun _ _ => sq_nonneg _)
  rw [a.energy_identity h] at hi
  unfold dirichlet
  rw [a.D_apply]
  linarith

theorem dirichlet_le (h : Marking S) (v : E) : a.dirichlet S v ≤ 2*‖v‖^2 := by
  have hn : ‖a.D S v‖ ≤ ‖v‖+‖v‖ := by
    rw [a.D_apply]
    exact norm_sub_le_of_le le_rfl (a.step_le h v)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm v _).trans
    ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans (by ring_nf; exact le_rfl)))

theorem D_norm (h : Marking S) (v : E) : ‖a.D S v‖^2 ≤ 2*a.dirichlet S v := by
  rw [dirichlet,a.D_apply,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (a.step_le h v) 2]

theorem half_apply (S : Finset G) (v : E) : a.halfWalk S v = v - (1/2:ℝ) • a.D S v := rfl

theorem norm_drop (S : Finset G) (v : E) :
    ‖v‖^2 - ‖a.halfWalk S v‖^2 ≤ a.dirichlet S v := by
  rw [a.half_apply,norm_sub_sq_real,real_inner_smul_right,dirichlet]
  linarith [sq_nonneg ‖(1/2:ℝ) • a.D S v‖]

theorem energy_drop (h : Marking S) (v : E) :
    ‖a.D S v‖^2/2 ≤ a.dirichlet S v - a.dirichlet S (a.halfWalk S v) := by
  have he := a.dirichlet_le h (a.D S v)
  unfold dirichlet at he ⊢
  rw [a.half_apply,map_sub,map_smul,inner_sub_right,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    a.D_pair h v (a.D S v),real_inner_self_eq_norm_sq]
  linarith

theorem half_dist (h : Marking S) (v : E) :
    dist v (a.halfWalk S v)^2 ≤ a.dirichlet S v := by
  rw [dist_eq_norm,a.half_apply,sub_sub_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith [a.D_norm h v,sq_nonneg ‖a.D S v‖]

theorem iter_lim [CompleteSpace E] (h : Marking S)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hgap : ∀ v, 2*η*a.dirichlet S v ≤ ‖a.D S v‖^2)
    (w : E) (hw : ∀ z, a.D S z = 0 → ⟪z,w⟫ = 0) :
    Tendsto (fun n : ℕ => (a.halfWalk S)^[n] w) atTop (𝓝 0) := by
  let u := fun n : ℕ => (a.halfWalk S)^[n] w
  have hu (n : ℕ) : u (n+1) = a.halfWalk S (u n) := Function.iterate_succ_apply' _ n _
  have h0 : u 0 = w := rfl
  have hp : 0 ≤ 1-η := sub_nonneg.mpr hη'
  have hs (n : ℕ) : a.dirichlet S (u n) ≤ a.dirichlet S w*(1-η)^n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hu,pow_succ,←mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih hp)
      linarith [hgap (u n),a.energy_drop h (u n)]
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_geometric (√(1-η)) (√(a.dirichlet S w))
      ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
    intro n
    rw [hu]
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (a.dirichlet_nonneg h w),←pow_mul,mul_comm n,
      pow_mul,Real.sq_sqrt hp]
    exact (a.half_dist h _).trans (hs n)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hy' : a.halfWalk S y = y := by
    refine tendsto_nhds_unique ((a.halfWalk S).continuous.continuousAt.tendsto.comp hy) ?_
    exact Tendsto.congr hu ((tendsto_add_atTop_iff_nat 1).mpr hy)
  have hdy : a.D S y = 0 := by
    rw [a.half_apply,sub_eq_self] at hy'
    exact (smul_eq_zero.mp hy').resolve_left (by norm_num)
  have horth (n : ℕ) : ⟪y,u n⟫ = 0 := by
    induction n with
    | zero => exact hw y hdy
    | succ n ih =>
      rw [hu,a.half_apply,inner_sub_right,real_inner_smul_right,a.D_pair h,hdy,
        inner_zero_left,ih,mul_zero,sub_zero]
  have hy0 : ⟪y,y⟫ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.inner hy)
      (Tendsto.congr (fun n => (horth n).symm) tendsto_const_nhds)
  exact (inner_self_eq_zero.mp hy0) ▸ hy

theorem gap_rayleigh [CompleteSpace E] (h : Marking S)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hgap : ∀ v, 2*η*a.dirichlet S v ≤ ‖a.D S v‖^2)
    (w : E) (hw : ∀ z, a.D S z = 0 → ⟪z,w⟫ = 0) :
    η*‖w‖^2 ≤ a.dirichlet S w := by
  let u := fun n : ℕ => (a.halfWalk S)^[n] w
  have hstep (v : E) :
      η*‖v‖^2 - a.dirichlet S v ≤ η*‖a.halfWalk S v‖^2 - a.dirichlet S (a.halfWalk S v) := by
    linarith only [a.energy_drop h v,hgap v,mul_le_mul_of_nonneg_left (a.norm_drop S v) hη.le]
  have hi (n : ℕ) : η*‖w‖^2 - a.dirichlet S w ≤ η*‖u n‖^2 - a.dirichlet S (u n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hu : u (n+1) = a.halfWalk S (u n) := Function.iterate_succ_apply' _ n _
      rw [hu]
      exact ih.trans (hstep _)
  have hh := a.iter_lim h hη hη' hgap w hw
  have he : η*‖w‖^2 - a.dirichlet S w ≤ η*‖(0:E)‖^2 :=
    ge_of_tendsto ((hh.norm.pow 2).const_mul η) (Eventually.of_forall fun n =>
      (hi n).trans (sub_le_self _ (a.dirichlet_nonneg h _)))
  simpa only [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,sub_nonpos] using he

theorem small_drift [CompleteSpace E] (h : Marking S)
    (hη : 0 < η) (hη' : η ≤ 1)
    (w : E) (hw : ∀ z, a.D S z = 0 → ⟪z,w⟫ = 0)
    (hsmall : a.dirichlet S w < η*‖w‖^2) :
    ∃ v : E, avg S (fun s => ‖a.delta v s‖^2) = 1 ∧ ‖v-a.step S v‖^2 ≤ η := by
  have hgap : ¬ (∀ v, 2*η*a.dirichlet S v ≤ ‖a.D S v‖^2) :=
    fun hg => hsmall.not_ge (a.gap_rayleigh h hη hη' hg w hw)
  push Not at hgap
  obtain ⟨v,hv⟩ := hgap
  have hpos : 0 < a.dirichlet S v :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hv) (by positivity)
  let c := (√(2*a.dirichlet S v))⁻¹
  have hc : c^2 * (2*a.dirichlet S v) = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  refine ⟨c • v,?_,?_⟩
  · rw [a.energy_identity h,←a.D_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
    unfold dirichlet at hc
    linarith only [hc]
  · rw [←a.D_apply,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hv.le (sq_nonneg c),congrArg (η*·) hc]

end Rotation

end Vtlean.NonVN
