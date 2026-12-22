/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotTraceCost
public import PowerGap.IntervalPilotTurnTolerance
public import PowerGap.PilotPrelude

/-! A common distribution of conjugators, at the precision needed for the exceptional projection alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

set_option exponentiation.threshold 1500000

variable {L : Type} [Finite L] [DecidableEq (Rot E)] {t i h q : ℕ} {big : 6000001 ≤ t}
  {s r : Finset L} {U : L → Rot E} {J K D : E →L[ℝ] E}
theorem coarse_scalar_cut (a : Ready big i h s U J K)
    (symm : D.toLinearMap.IsSymmetric)
    (fixed : Fixed (relatives s U) id D (blockTrack t i h*tower t 20835)) :
    ∃ (θ : ℝ) (P : Submodule ℝ E), |θ| ≤ ‖D‖ ∧ finrank ℝ P < 2*t^(splitSize t (finrank ℝ E)) ∧
      ‖Pᗮ.starProjection * (D-θ • 1)‖ ≤ (tower t 4)⁻¹ := by
  let p := blockStages (splitSize t (finrank ℝ E)) big a.dim a.index
  obtain ⟨x,hx,hard,_⟩ := a.cells.uniform
  have q : t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by have := pair_rank big a.rank; omega
  have f : (finrank ℝ E : ℝ)^2*(p.g⁻¹*(2*p.test h)) ≤
      (outer big).τ i-4*blockTrack t i h :=
    le_sub_iff_add_le.mpr (p.fit h a.stage _ le_rfl)
  have tiny : blockTrack t i h * tower t 20835 ≤ 2*p.test h := by
    refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 20835 ≤ 20835))
      ((block_δ big i).le.trans (block_base big i h))).trans ?_
    exact le_mul_of_one_le_left (p.ep _ a.stage) (by norm_num)
  have g (y) (hy : y ∈ s) : ‖D*op ((U x)⁻¹*U y)-op ((U x)⁻¹*U y)*D‖ ≤ 2*p.test h :=
    (fixed _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)).trans tiny
  obtain ⟨θ,P,u,r,_,m⟩ := hard.median p.rp q symm g p.gp f
  exact ⟨θ,P,u,r,m.trans (p.gap _ le_rfl)⟩

theorem turn_law (a : Ready big i h s U J K) :
    ∃ (law : Law E) (q : ℕ), law.Short (relatives s U) q ∧
      (2*(q:ℝ)+1)*(blockTrack t i h*tower t 20775) ≤ (tower t 20550)⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed (relatives s U) id (law.mean (tilted P))
        (blockTrack t i h*tower t 20835) := by
  have p := turn_positive big i h
  let e := blockTrack t i h*tower t 20810
  have ep : 0 < e := mul_pos p (tower_pos _ _)
  have sm : e ≤ 1 := (turn_tiny big a.index a.stage).trans (inv_le_one_of_one_le₀ (tower_one _ _))
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,short,test⟩ := short_law (a := 0) (l := t^287363)
    (relatives s U) ep p (turn_box big i h) lo le_rfl
  rw [pow_zero,inv_one,mul_one] at test
  refine ⟨law,_,short,turn_short_move big a.index a.stage (turn_length big a.dim i h hi).1,?_⟩
  intro P V hv
  refine (tilted_fix P test p.le ep.le V hv).trans ?_
  have z : blockTrack t i h ≤ e := le_mul_of_one_le_right p.le (tower_one _ _)
  have u : 8*e ≤ blockTrack t i h*tower t 20835 := by
    unfold e
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ p.le
    have r := (by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 20810 (by decide))
    exact (mul_le_mul_of_nonneg_right r (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  linarith only [z,u,mul_le_of_le_one_right p.le sm]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The projection rank and scalar error fit the same bound at every step, with an allowance depending on dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

set_option exponentiation.threshold 1500000

variable {L : Type} [Finite L] [DecidableEq (Rot E)] {t i h q : ℕ} {big : 6000001 ≤ t}
  {s r : Finset L} {U : L → Rot E} {J K D : E →L[ℝ] E}

theorem tilt_allowance {k d w f : ℝ} (dp : 0 ≤ d) (fp : 0 < f)
    (rank : 4*k*w ≤ d) (tiny : 2*w ≤ f) :
    (2*k+d*f⁻¹)*w ≤ d := by
  have a : 2*w*f⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one fp]; exact tiny
  linarith only [rank,mul_le_mul_of_nonneg_left a dp]

theorem tilt_price (a : Ready big i h s U J K) (rank : finrank ℝ Q < 2*t^(splitSize t (finrank ℝ E))) :
    (2*(finrank ℝ Q:ℝ)+finrank ℝ E*(tower t 4)⁻¹)*power t (turnError t (finrank ℝ E)) ≤ finrank ℝ E := by
  apply tilt_allowance (by positivity) (tower_pos _ _)
  · have n : (finrank ℝ Q:ℝ) ≤ 2*power t (splitSize t (finrank ℝ E)) := by unfold power; exact_mod_cast rank.le
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n
      (by norm_num : (0:ℝ) ≤ 4)) (power_pos big (turnError t (finrank ℝ E))).le
    refine h.trans ?_
    rw [← mul_assoc,mul_assoc,power_mul]
    rw [show (4:ℝ)*2=8 by norm_num]
    exact turns_fee big a.rank
  have t0 : 2*power t (turnError t (finrank ℝ E)) ≤ power t 300001 :=
    power_gain big (by have := turns_bound t (finrank ℝ E); unfold turnError; omega) (by norm_num)
  exact t0.trans (projected_dim big le_rfl 4 (by decide))

theorem auxiliary_drops (a : Ready big i h s U J K) (one : 1 ∈ relatives s U)
    (rk : finrank ℝ P * t^508 ≤ finrank ℝ E) :
    ∃ q : ℕ, (2*(q:ℝ)+1)*(blockTrack t i h*tower t 20775) ≤ (tower t 20550)⁻¹ ∧
      Drops P ((relatives s U)^q) (power t 507) (turns t (finrank ℝ E)) := by
  obtain ⟨law,q,short,len,fix⟩ := turn_law a
  obtain ⟨θ,Q,p,r,c⟩ := coarse_scalar_cut a (tilted_symmetric law P) (fix P)
  have d := (power_pos big _).trans_le (Nat.cast_le.mpr a.rank : power t 287396 ≤ (finrank ℝ E:ℝ))
  refine ⟨q,len,drop_projection d (power_one big _) one short p c ?_ ?_ (tilt_price a r)⟩
  · rw [mul_comm 4,mul_assoc]
    have k : (finrank ℝ P:ℝ)*power t 508 ≤ finrank ℝ E := by unfold power; exact_mod_cast rk
    exact (mul_le_mul_of_nonneg_left (power_gain big (by decide) (by norm_num)) (by positivity)).trans k
  rw [slot_power]
  exact power_gain big (by unfold turnError;omega) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use the original marking to record the signed rows after applying the chosen rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1200000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

omit [DecidableEq I] in
theorem freeze_right [Nonempty D] (ne : s.Nonempty) (U : L → Rot E) (W : Rot E)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (l : ℕ) (ρ : ℝ) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*(Fintype.card (I × M)*finrank ℝ E))*price r U ρ ∧
      ∀ a ∈ r, ∀ c ∈ r, ∀ i j, ‖((U a*W)⁻¹*(U c*W)) (probe b (u i) j)-probe b (u i) j‖ ≤
        ((2:ℝ)^l)⁻¹ := by
  let f := Fintype.equivFin (I × M)
  let v := fun p : I × M => probe b (u p.1) p.2
  obtain ⟨r,sub,good,keep,k⟩ := fix_tuple ne U (fun x => W (v (f.symm x)))
    (fun x => (W.norm_map _).le.trans (probe_norm _ _ _)) l ρ
  refine ⟨r,sub,good,keep,fun a ha c hc i j => ?_⟩
  have e := k c hc a ha (f (i,j))
  rw [f.symm_apply_apply] at e
  rw [← (U a*W).norm_map,map_sub]
  change ‖(U a*W) ((U a*W).symm ((U c*W) (v (i,j))))-(U a*W) (v (i,j))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A cell of the same cost after rotating every probe. The new cell can be taken inside any preceding cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1500000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem rotated_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^20530)
    {samples : ℕ} (ys : samples ≤ 300001) (fee : Fintype.card I*t^samples ≤ t^287339)
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 20760))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^samples))) :
    ∀ {q : ℕ}, (2*(q:ℝ)+1)*(blockTrack t i h*tower t 20760) ≤ (tower t 20550)⁻¹ →
    ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^287368)*price z U ((weak big).ρ 0) ∧
      ∀ x ∈ z, ∀ y ∈ z,
        ‖(op (U x*W) - op (U y*W))*mat (sampled u v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^samples) := ⟨by positivity⟩
  intro q bound W hw r inc ne
  obtain ⟨z,sub,n,keep,fix⟩ := freeze_right ne U W b u (t^9) ((weak big).ρ 0)
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact probe_cost_pair big fee
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨inc (sub hy),inc (sub hx)⟩,rfl⟩
  have d : Fintype.card D ≤ t^300001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^300001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^samples)) ≤ t^300001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp ys
  have act := test_shift test m hw
  rw [show W⁻¹*((U y)⁻¹*U x)*W = (U y*W)⁻¹*(U x*W) by
    rw [mul_inv_rev]; simp only [mul_assoc]] at act
  have ep := mul_pos (turn_positive big i h) (tower_pos t 20760)
  have p := padded_motion b (by positivity) act (fix y hy x hx) (pad_cost big d d) (pad_cost big sz d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 20540) (by decide)
    bound (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Trim the eigenspaces whose absolute eigenvalues exceed the inverse fourth power of the working parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1200000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem tilt_discard {m : ℕ} (big : 6000001 ≤ t) (symm : D.toLinearMap.IsSymmetric)
    (small : ‖vec D‖^2 * power t (m+8) ≤ (finrank ℝ E : ℝ)) :
    ∃ P : Submodule ℝ E, finrank ℝ P * t^m ≤ finrank ℝ E ∧
      ‖D*Pᗮ.starProjection‖ ≤ (power t 4)⁻¹ := by
  have f := power_pos big 4
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  let s : Finset (Fin (finrank ℝ E)) := {i | (power t 4)⁻¹ < |a i|}
  have lim : (s.card:ℝ)*((power t 4)⁻¹:ℝ)^2 ≤ ‖vec D‖^2 := by
    rw [vec_norm b]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg ‖D (b i)‖))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [d.eval,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one]
    exact pow_le_pow_left₀ (by positivity) ((mem_filter.mp hi).2.le) _
  refine ⟨axis b s,?_,?_⟩
  · rw [axis_rank]
    have z : (s.card:ℝ) * power t m ≤ (finrank ℝ E:ℝ) := by
      refine le_trans ?_ small
      rw [inv_pow,← div_eq_mul_inv] at lim
      refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos (power_pos big 4) 2)).mp lim)
        (power_pos big _).le).trans_eq ?_
      rw [mul_right_comm,slot_power,mul_assoc,power_mul]
    unfold power at z
    exact_mod_cast z
  have k := d.residual s 0 (show (0:ℝ) ≤ (power t 4)⁻¹ by positivity)
    (fun i h => by simpa [s] using h)
  rw [zero_smul,sub_zero] at k
  rwa [← adjoint.norm_map,transpose_mul,proj_adj,d.adj]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Each transformed probe cell controls the difference of two rotations after subtracting its product with the transformed projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem moved_fine (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/100000000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := projected_dim big dim 3 (by decide)
  have b : (100000000:ℝ) ≤ tower t 3 := by
    have aux : 100000000 ≤ t^300001 := ((by decide : 100000000 ≤ (6000001:ℕ)^2).trans
      (Nat.pow_le_pow_left big 2)).trans (Nat.pow_le_pow_right (by omega) (by decide))
    simpa using projected_dim big aux 3 (by decide)
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem seen_fine (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000000)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000000 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D*Pᗮ.starProjection = D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D*Pᗮ.starProjection = _ + D*((1-A)*Pᗮ.starProjection)
    rw [← mul_assoc D (1-A),mul_sub D 1 A,mul_one,sub_mul D (D*A),add_sub_cancel]
  have c : ‖D*A*Pᗮ.starProjection‖ ≤ 1/100000000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_fine big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have f : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D*Pᗮ.starProjection‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add c f).trans_eq (by norm_num))

theorem turn_fine (big : 6000001 ≤ t) {j : ℕ} (lo : 2 ≤ j) :
    (power t j)⁻¹ ≤ 1/100000000 := by
  rw [← one_div]
  have n : 100000000 ≤ t^j := ((by decide : 100000000 ≤ (6000001:ℕ)^2).trans
    (Nat.pow_le_pow_left big 2)).trans (Nat.pow_le_pow_right (by omega) lo)
  refine one_div_le_one_div_of_le (by norm_num) ?_
  unfold power
  exact_mod_cast n

theorem cell_difference (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ (power t 4)⁻¹)
    {A : Rot E} (near : ‖(op (V*A)-op (W*A))*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)-(op V-op W)*tilted P A‖ ≤ 3/100000000 := by
  have h := seen_fine big dim (cut.trans (turn_fine big (by decide))) near
  rw [← op_right A,sub_mul,mul_assoc _ (tilted P A),tilted,mul_assoc _ (op A⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Accumulate the projection product in the same order as the energy drop. The errors add because the old product is a contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

omit [FiniteDimensional ℝ E] in
theorem turn_triangle {D : E →L[ℝ] E} (c : ‖X‖ ≤ 1)
    (a : ‖D-D*X‖ ≤ ρ) (b : ‖D-D*Y‖ ≤ δ) :
    ‖D-D*(Y*X)‖ ≤ ρ+δ := by
  have e : D-D*(Y*X) = (D-D*X)+(D-D*Y)*X := by
    rw [sub_mul,mul_assoc]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add a ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) c).trans b)))

variable {L : Type} [Finite L] {s : Finset L} {U : L → Rot E} {m j l : ℕ} {z : ℝ}

theorem repeat_cells (ne : s.Nonempty)
    (drop : Drops P A z m)
    (take : ∀ V ∈ A, ∀ u ⊆ s, u.Nonempty →
      ∃ r ⊆ u, r.Nonempty ∧ price u U ρ ≤ 2^l*price r U ρ ∧
        ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P V‖ ≤ δ)
    (low : j ≤ m) :
    ∃ r ⊆ s, r.Nonempty ∧ price s U ρ ≤ 2^(j*l)*price r U ρ ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*z^j ≤ (finrank ℝ E:ℝ) ∧
        ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*X‖ ≤ j*δ := by
  induction j with
  | zero =>
    refine ⟨s,Subset.rfl,ne,by simp,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,un,uc,X,xp,xm,xe⟩ := ih (by omega)
    obtain ⟨V,hV,y⟩ := drop j low X xp xm
    obtain ⟨r,ru,rn,rc,re⟩ := take V hV u us un
    refine ⟨r,ru.trans us,rn,?_,tilted P V*X,?_,y,?_⟩
    · rw [Nat.succ_mul,pow_add,mul_assoc]
      exact uc.trans (Nat.mul_le_mul_left _ rc)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        (tilted_bound _ _))
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru hx) w (ru hw)) (re x hx w hw)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Truncate the product using the positive operator X*X. Its squared Hilbert–Schmidt norm is at most that of X. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1200000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem tilt_gram (D : E →L[ℝ] E) (h : ‖D‖ ≤ 1) :
    ‖vec (adjoint D*D)‖^2 ≤ ‖vec D‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b,vec_norm b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact ((adjoint D).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((adjoint.norm_map _).le.trans h))

theorem tilt_gram_symm (D : E →L[ℝ] E) :
    (adjoint D*D).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪adjoint D (D x),y⟫ = ⟪x,adjoint D (D y)⟫
  rw [adjoint_inner_left,adjoint_inner_right]

theorem turn_spectrum (big : 6000001 ≤ t) (h : ‖D‖ ≤ 1)
    (size : ‖vec D‖^2*(power t 507)^(turns t (finrank ℝ E)) ≤ finrank ℝ E) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q * t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      ‖D * Qᗮ.starProjection‖ ≤ 1/100000000 := by
  have y : ‖vec (adjoint D * D)‖^2 * power t ((turnRank t (finrank ℝ E))+8) ≤ finrank ℝ E := by
    rw [slot_power] at size
    exact (mul_le_mul (tilt_gram D h) (power_mono big (turns_target t _))
      (power_pos big _).le (sq_nonneg _)).trans size
  obtain ⟨Q,rk,cut⟩ := tilt_discard big (tilt_gram_symm D) y
  refine ⟨Q,rk,le_trans ?_ (turn_fine big (by decide : 2 ≤ 2))⟩
  apply le_of_sq_le_sq _ (inv_nonneg.mpr (power_pos big _).le)
  rw [← norm_gram,transpose_mul,proj_adj,mul_assoc,← mul_assoc (adjoint D),inv_pow,slot_power]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    Qᗮ.starProjection_norm_le).trans cut)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recording the remaining operator only inside the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1200000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

def compression (P : Submodule ℝ E) (V : Rot E) : P →L[ℝ] P :=
  P.orthogonalProjectionOnto.comp (columns P V)

theorem compression_cost {L : Type} [Finite L] (P : Submodule ℝ E)
    (r : Finset L) (U : L → Rot E) (l : ℕ) :
    cost r (fun i => compression P (U i)) ((2:ℝ)^l)⁻¹ ≤
      2^((l+3)*(finrank ℝ P * finrank ℝ P)) := by
  have c (i) : ‖compression P (U i)‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      P.orthogonalProjectionOnto_norm_le).trans (columns_le _ _))
  have a := unit_family_cost r (fun i => compression P (U i)) (fun i _ => c i) l
  rwa [← (LinearMap.toContinuousLinearMap : (P →ₗ[ℝ] P) ≃ₗ[ℝ] P →L[ℝ] P).finrank_eq,
    Module.finrank_linearMap] at a

theorem compression_projected
    (recorded : ‖compression P V-compression P W‖ ≤ δ) :
    ‖P.starProjection*(op V-op W)*P.starProjection‖ ≤ δ := by
  let M := compression P V-compression P W
  have eq : P.starProjection*(op V-op W)*P.starProjection =
      P.subtypeL.comp (M.comp P.orthogonalProjectionOnto) := by
    ext x
    simp only [M,compression,columns,comp_apply,sub_apply,mul_apply_eq_comp,
      map_sub,starProjection_apply]
    rfl
  have le : ‖P.subtypeL‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact le_rfl
  rw [eq]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) le).trans ?_)
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    P.orthogonalProjectionOnto_norm_le).trans recorded)

theorem compression_triangle
    (rec : ‖compression P V-compression P W‖ ≤ ((2:ℝ)^18)⁻¹)
    (left : ‖Pᗮ.starProjection*(op V-op W)‖ ≤ 6/100000)
    (right : ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000) :
    ‖op V-op W‖ ≤ 3/10000 := by
  let D := op V-op W
  have eq : D = P.starProjection*D*P.starProjection +
      Pᗮ.starProjection*D*P.starProjection+D*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub D 1 _,mul_one]
    abel
  have g : ‖Pᗮ.starProjection*D*P.starProjection‖ ≤ 6/100000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      P.starProjection_norm_le).trans left)
  change ‖D‖ ≤ _
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (compression_projected rec) g)) right).trans ?_)
  norm_num

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use one anchor for the whole probe cell so that the remaining record has square size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem compressed_recovery {A : Rot E} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (rec : ‖compression P (A⁻¹*V)-compression P (A⁻¹*W)‖ ≤ ((2:ℝ)^18)⁻¹)
    (v : ‖(op V-op A)*mat Y‖ ≤ (tower t 4)⁻¹)
    (w : ‖(op W-op A)*mat Y‖ ≤ (tower t 4)⁻¹)
    (ne : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  have g := anchored_motion (seen_complement big dim cut v)
  have h := anchored_motion (seen_complement big dim cut w)
  have z : ‖Pᗮ.starProjection*(op (A⁻¹*V)-op (A⁻¹*W))‖ ≤ 6/100000 := by
    rw [← sub_sub_sub_cancel_right (op (A⁻¹*V)) (op (A⁻¹*W)) 1,mul_sub Pᗮ.starProjection]
    exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (by norm_num))
  have r : ‖(op (A⁻¹*V)-op (A⁻¹*W))*Pᗮ.starProjection‖ ≤ 3/100000 := by
    rw [map_mul,map_mul,← mul_sub,mul_assoc,op_left]
    exact seen_complement big dim cut ne
  have u := compression_triangle rec z r
  rw [map_mul,map_mul,← mul_sub,op_left] at u
  exact u.trans_eq (by change (3:ℝ)/10000 = widthAt (t^300000) 3 0; norm_num [widthAt])

theorem small_anchored_square {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*mat Y‖ ≤ (tower t 4)⁻¹) :
    price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ P)) := by
  obtain ⟨a,ha⟩ := ne
  let F := fun x => (U a)⁻¹*U x
  obtain ⟨f,b,c⟩ := realization r (fun x => compression P (F x)) ((2:ℝ)^18)⁻¹
  refine cells.bound ⟨f,b.trans (compression_cost P r F 18),fun x hx y hy h eq => ?_⟩
  exact compressed_recovery (A := U a) big dim cut (c _ hx _ hy h eq)
    (near _ hx _ ha) (near _ hy _ ha) (near _ hx _ hy)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Only the final high singular directions of the product have to be recorded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem turned_recovery {A : Rot E} (big : 6000001 ≤ t)
    (rec : ‖compression P (A⁻¹*V)-compression P (A⁻¹*W)‖ ≤ ((2:ℝ)^18)⁻¹)
    (v : ‖(op V-op A)*Pᗮ.starProjection‖ ≤ 3/100000)
    (w : ‖(op W-op A)*Pᗮ.starProjection‖ ≤ 3/100000)
    (ne : ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  have g := anchored_motion v
  have h := anchored_motion w
  have z : ‖Pᗮ.starProjection*(op (A⁻¹*V)-op (A⁻¹*W))‖ ≤ 6/100000 := by
    rw [← sub_sub_sub_cancel_right (op (A⁻¹*V)) (op (A⁻¹*W)) 1,mul_sub Pᗮ.starProjection]
    exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (by norm_num))
  have r : ‖(op (A⁻¹*V)-op (A⁻¹*W))*Pᗮ.starProjection‖ ≤ 3/100000 := by
    rw [map_mul,map_mul,← mul_sub,mul_assoc,op_left]
    exact ne
  have u := compression_triangle rec z r
  rw [map_mul,map_mul,← mul_sub,op_left] at u
  exact u.trans_eq (by change (3:ℝ)/10000 = widthAt (t^300000) 3 0; norm_num [widthAt])

theorem turned_square {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*Pᗮ.starProjection‖ ≤ 3/100000) :
    price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ P)) := by
  obtain ⟨a,ha⟩ := ne
  let F := fun x => (U a)⁻¹*U x
  obtain ⟨f,b,c⟩ := realization r (fun x => compression P (F x)) ((2:ℝ)^18)⁻¹
  refine cells.bound ⟨f,b.trans (compression_cost P r F 18),fun x hx y hy h eq => ?_⟩
  exact turned_recovery (A := U a) big (c _ hx _ hy h eq)
    (near _ hx _ ha) (near _ hy _ ha) (near _ hx _ hy)

theorem turn_cover {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t) (h : ‖D‖ ≤ 1)
    (size : ‖vec D‖^2*(power t 507)^(turns t (finrank ℝ E)) ≤ finrank ℝ E)
    (test : ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*D‖ ≤
      (↑((turns t (finrank ℝ E)):ℕ):ℝ)*(3/100000000)) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧ price r U ((weak big).ρ 0) ≤ 2^((18+3)*(k*k)) := by
  obtain ⟨Q,qk,cut⟩ := turn_spectrum big h size
  refine ⟨_,qk,turned_square r ne U big ?_⟩
  intro x hx y hy
  let B := op (U x)-op (U y)
  have g : ‖B‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have e : B*Qᗮ.starProjection = (B-B*D)*Qᗮ.starProjection + B*(D*Qᗮ.starProjection) := by
    rw [sub_mul B (B*D),mul_assoc B D,sub_add_cancel]
  change ‖B*Qᗮ.starProjection‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Qᗮ.starProjection_norm_le).trans (test x hx y hy)))
    ((norm_mul_le _ _).trans (mul_le_mul g cut (norm_nonneg _) (by norm_num)))).trans ?_)
  have f : ((turns t (finrank ℝ E):ℕ):ℝ) ≤ 110 := by exact_mod_cast (turns_bound t (finrank ℝ E)).2
  linarith only [f]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rotate the same probe list fifty times and record a single final compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem turned_price [Nonempty D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^20530)
    {samples : ℕ} (ys : samples ≤ 300001) (fee : Fintype.card I*t^samples ≤ t^287339)
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 20760))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^samples)))
    (small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      price s U ((weak big).ρ 0) ≤ 2^((turns t (finrank ℝ E))*(finrank ℝ E*t^287368)+(18+3)*(k*k)) := by
  have tp : 0 < t := by omega
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨P,rank,cut⟩ := small
  have one : 1 ∈ relatives s U := by
    obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel (U x)⟩
  obtain ⟨q,bd,drop⟩ := auxiliary_drops a one rank
  have bd' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 20760 ≤ 20775)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bd
  have record : ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
      ∃ z ⊆ r, z.Nonempty ∧
        price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^287368)*price z U ((weak big).ρ 0) ∧
          ∀ x ∈ z, ∀ y ∈ z, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P W‖ ≤
            3/100000000 := by
    intro W hw r inc n
    obtain ⟨z,sub,nz,keep,m⟩ := rotated_cell a b ord ys fee test u energy bd' W hw r inc n
    exact ⟨z,sub,nz,keep,fun x hx y hy => cell_difference big a.dim cut (m x hx y hy)⟩
  obtain ⟨r,_,nr,keep,X,xp,xm,cells⟩ := repeat_cells ne drop record le_rfl
  obtain ⟨k,rk,card⟩ := turn_cover r nr U big xp xm cells
  exact ⟨k,rk,keep.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ card)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common factor of the actual block dimension occurs in both records and in the lower bound for the number of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

/-- Pay separately for the probes and the columns left over. Both charges
contain the actual dimension, so it cancels before we use an upper bound. -/
theorem scaled_joint {d a b c : ℕ} (dp : 0 < d) (room : a+b < c) :
    d*a + b*d < d*c := by
  rw [mul_comm b,← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left room dp

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
