/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterArcLabels
public import PowerGap.ShorterCoreMidpoint
public import PowerGap.ShorterDiscReturnStart
public import PowerGap.ShorterKernelLeaf
public import PowerGap.ShorterScoreOdds
public import PowerGap.ShorterScoreRows
public import PowerGap.ShorterSummandChoice
public import PowerGap.ShorterSummandPinches

/-! A positive density of useful column indices for at least one row. The reciprocal loss pays both for subtracting the trace threshold and for the dimension of the test vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem row_total [FiniteDimensional ℝ F] (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    2*(N:ℝ)⁻¹*(s.card:ℝ)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (⟪x i,x j⟫-r)*⟪g i,g j⟫^2 := by
  have h := projected_mean x g v s dir
  have c := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 from
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [sub_mul,sum_sub_distrib,← Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left (frame_rank g s unit)
    (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity)
  linarith only [c,h,z]

theorem kernel_rows [FiniteDimensional ℝ F] (ne : s.Nonempty) (pos : 0 < N)
    (rp : 0 ≤ r) (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (norm : ∀ i ∈ s, ‖x i‖ = 1) (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧
      ∀ j ∈ u, r ≤ ⟪x i,x j⟫ ∧ (N:ℝ)⁻¹ ≤ ⟪g i,g j⟫^2 := by
  let f := fun i j => (⟪x i,x j⟫-r)*⟪g i,g j⟫^2
  obtain ⟨i,hi,h⟩ := rich_row ne _ f (row_total x g dir unit margin)
  have up (j : I) (hj : j ∈ s) : f i j ≤ ⟪g i,g j⟫^2 := by
    have k := real_inner_le_norm (x i) (x j)
    rw [norm i hi,norm j hj,one_mul] at k
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have small (j : I) (hj : j ∈ s) : f i j ≤ 1 := by
    have k := abs_real_inner_le_norm (g i) (g j)
    rw [unit i hi,unit j hj,one_mul] at k
    refine (up j hj).trans ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) k
  rw [two_mul] at h
  obtain ⟨u,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small h
  refine ⟨i,hi,u,sub,n,c,fun j hj => ⟨?_,(q j hj).trans (up j (sub hj))⟩⟩
  by_contra! z
  have a : f i j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sq_nonneg _)
  exact (inv_pos.mpr (Nat.cast_pos.mpr pos : (0:ℝ) < N)).not_ge ((q j hj).trans a)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The squared exterior inner product can cost exponentially many labels in the dimension. This is small compared with the available packing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t d r : ℕ}
set_option exponentiation.threshold 25000000

def rowLoss (d : ℕ) : ℕ := 2^(4*d)

theorem rowLoss_pos (d : ℕ) : 0 < rowLoss d := by unfold rowLoss; positivity

theorem row_afford (big : 6000001 ≤ t) (large : t^2309996 ≤ d)
    (cost : r ≤ 2^(2*d)) :
    2*(rowLoss d:ℝ)⁻¹*r ≤ invPower t 371000 := by
  have p : 0 < t := by omega
  have a : t^4 ≤ d := (Nat.pow_le_pow_right p (by decide)).trans large
  have z : t^371000 ≤ (2:ℕ)^(t^4) := by
    have h := polynomial_le_tower big (by decide : 371000 ≤ 10000000) 4 (by decide)
    unfold power tower at h
    exact_mod_cast h
  have c : 2*r*t^371000 ≤ rowLoss d := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cost) z).trans ?_
    rw [← pow_succ',← pow_add]
    have q : 1 ≤ t^4 := one_le_pow₀ p
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_right_comm,← div_eq_mul_inv,invPower,← one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (rowLoss_pos _)) (power_pos big _),one_mul]
  unfold power
  exact_mod_cast c

theorem row_small (big : 6000001 ≤ t) (large : t^2309996 ≤ d) :
    (rowLoss d:ℝ)⁻¹ ≤ invPower t 371000 := by
  have h := row_afford big large (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^(2*d))
  rw [Nat.cast_one,mul_one] at h
  linarith only [h,inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (rowLoss d))]

theorem row_detect (big : 6000001 ≤ t) (dp : 0 < d) :
    invPower t 1^d < (rowLoss d:ℝ)⁻¹ := by
  rw [invPower,inv_pow]
  apply (inv_lt_inv₀ (pow_pos (power_pos big _) _) (Nat.cast_pos.mpr (rowLoss_pos _))).mpr
  have e : rowLoss d < (t^1)^d := by
    rw [rowLoss,pow_mul,pow_one]
    exact Nat.pow_lt_pow_left (by omega) dp.ne'
  unfold power
  exact_mod_cast e

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A cell of almost projective scalars has small ordinary diameter after recording just one complex number per label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E]

theorem phase_near (big : 6000001 ≤ t) (p : ScalarList J K) (U : Rot E)
    (near : 1-bias J U ≤ invPower t 204) :
    ‖frame (deviation J U)‖ ≤ invPower t 101 := by
  apply le_of_sq_le_sq _ (invPower_pos big _).le
  rw [deviation_square p,sq (invPower t 101),invPower_mul]
  have slack := invPower_gain big (by decide : 101+101 < 204) (by norm_num : (2:ℝ) ≤ 6000001)
  nlinarith only [near,slack,sq_nonneg (1-bias J U)]

theorem phase_diameter (big : 6000001 ≤ t) (p : ScalarList J K)
    (x : 1-bias J U ≤ invPower t 204) (y : 1-bias J V ≤ invPower t 204)
    (gap : ‖rotTrace J U-rotTrace J V‖ ≤ ((2:ℝ)^(t^4))⁻¹) :
    separation U V ≤ invPower t 100/2 := by
  let m := fun X => scaleMatrix J (rotTrace J X)
  have c := (frame_small (m U-m V)).trans
    ((scale_difference (scalar_cases p).1 _ _).trans gap)
  have a := phase_near big p U x
  have b := phase_near big p V y
  rw [deviation,frame_sub] at a b
  rw [frame_sub] at c
  have q : ((2:ℝ)^(t^4))⁻¹ ≤ invPower t 101 :=
    (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
      (polynomial_le_tower big (by decide) _ (by decide))
  have r := (norm_sub_le_norm_sub_add_norm_sub (frame (op U)) (frame (m U)) (frame (op V))).trans
    (add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ (frame (m V)) _).trans
      (add_le_add (c.trans q) ((norm_sub_rev _ _).le.trans b))))
  have gain := invPower_gain big (by decide : 100 < 101) (by norm_num : (6:ℝ) ≤ 6000001)
  exact r.trans (by linarith only [gain])

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The phase restriction costs less than one row selection. This statement counts labels, with no restriction on their ambient type. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem phase_cell {I : Type} {s : Finset I} {d : ℕ} (big : 6000001 ≤ t)
    (rank : t^2309996 ≤ d) (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ rowLoss d*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^(t^4))⁻¹ := by
  obtain ⟨u,sub,n,c,q⟩ := complex_cell ne f bd (t^4)
  have a : t^4 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans rank
  have b : t ≤ t^4 := Nat.le_self_pow (by decide) _
  exact ⟨u,sub,n,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show (t^4+3)*2 ≤ 4*d by omega))),q⟩

theorem scalar_part [Nontrivial E] (big : 6000001 ≤ t)
    (rank : t^2309996 ≤ finrank ℝ E) (p : ScalarList J K) (ne : a.Nonempty)
    (high : ∀ Y ∈ a, 1-bias J (X⁻¹*Y) ≤ invPower t 204) :
    ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)*u.card ∧
      ∀ Y ∈ u, ∀ Z ∈ u, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨u,sub,n,c,q⟩ := phase_cell big rank ne
    (fun Y => rotTrace J (X⁻¹*Y)) (fun _ _ => rotTrace_bound p _)
  refine ⟨u,sub,n,c,fun Y y Z z => ?_⟩
  have h := phase_diameter big p (high Y (sub y)) (high Z (sub z)) (q Y y Z z)
  rwa [separation_left] at h

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! First retain a common projection on a direction, then choose an anchor with many positive pairings. The common projection still controls every smaller cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem projection_row (ne : s.Nonempty) (pos : 0 < N)
    (norm : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : (N:ℝ)⁻¹ ≤ ‖v‖^2/8) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*(N*u.card) ∧
      ∀ j ∈ u, ‖v‖^2/2 ≤ ⟪x j,v⟫ ∧ ‖v‖^2/8 ≤ ⟪x i,x j⟫ := by
  have len : ‖v‖^2 ≤ ‖v‖ := by
    rw [← avg]
    refine expect_le ne (fun i hi => (real_inner_le_norm (x i) v).trans_eq ?_)
    rw [norm i hi,one_mul]
  have small (i : I) (hi : i ∈ s) : ⟪x i,v⟫ ≤ 1 := by
    have h := real_inner_le_norm (x i) v
    rw [norm i hi,one_mul] at h
    nlinarith only [len,h]
  have bound : ‖v‖^2/2+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, ⟪x i,v⟫ := by
    rw [avg]
    linarith only [eps,sq_nonneg ‖v‖]
  obtain ⟨w,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small bound
  have h := projected_mean x (fun _ => (1:ℝ)) v w q
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at h
  have t : ‖v‖^2/8*2*(w.card:ℝ)^2 ≤ ∑ i ∈ w, ∑ j ∈ w, ⟪x i,x j⟫ := by
    linarith only [h]
  have small' (i : I) (hi : i ∈ w) (j : I) (hj : j ∈ w) : ⟪x i,x j⟫ ≤ 1 := by
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm _ (sub hi),norm _ (sub hj),one_mul])
  obtain ⟨i,hi,u,su,hu,k,p⟩ := many_projections n pos (by positivity) small' t eps
  exact ⟨i,sub hi,u,su.trans sub,hu,c.trans (Nat.mul_le_mul_left _ k),
    fun j hj => ⟨q j (su hj),p j hj⟩⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! An anchor forces approximate involutions with aligned square phases. Retaining a cell preserves a common projection against the original mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

theorem anchored_phase {ℓ : ℕ} (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2309996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L) (bad : ¬ HigherStart t ℓ J L) :
    ∃ X ∈ a, ∃ u ⊆ a, u.Nonempty ∧ a.card ≤ rowLoss (finrank ℝ E)^3*u.card ∧
      (∀ Y ∈ u, meanScore a/2 ≤ ⟪point Y,frame (rotMean a)⟫) ∧
      (∀ Y ∈ u, PhaseClose J (X⁻¹*Y) (invPower t (ℓ+4+100))) ∧
      ∀ Y ∈ u, ∀ Z ∈ u, ‖rotTrace J ((X⁻¹*Z)*(X⁻¹*Z)) -
        rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))‖ ≤ invPower t (ℓ+4+100) := by
  have low : invPower t (ℓ+4) ≤ meanScore a/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact (invPower_gain big (by omega) (by norm_num)).trans hi
  obtain ⟨X,hX,w,sub,n,c,e⟩ := projection_row ne (rowLoss_pos (finrank ℝ E))
    (fun Y _ => point_unit Y) (mean_id a) ((row_small big rank).trans ((invPower_mono big (by omega)).trans low))
  let B := fun Y => rotTrace J ((X⁻¹*Y)*(X⁻¹*Y))
  obtain ⟨u,us,m,d,j⟩ := phase_cell big rank n B (fun _ _ => rotTrace_bound p _)
  refine ⟨X,hX,u,us.trans sub,m,?_,fun _ v => (e _ (us v)).1,?_,?_⟩
  · rw [show rowLoss (finrank ℝ E)^3 =
      rowLoss (finrank ℝ E)*(rowLoss (finrank ℝ E)*rowLoss (finrank ℝ E)) by ring,
      mul_assoc,mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))
  · intro Y hy
    have v := (e Y (us hy)).2
    rw [point,point,frame_pair] at v
    exact phase_bad (b := (ℓ+4)) big p one bad (mem _ hX _ (sub (us hy)))
      (low.trans (v.trans (le_abs_self _)))
  intro Y hy Z hz
  exact (j Z hz Y hy).trans ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
    (polynomial_le_tower big (by omega) _ (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The graph kernel makes the contribution of near involutions too small. Failure of the stronger trace dichotomy therefore produces a cell of small diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

set_option maxHeartbeats 650000 in
theorem concentrated_rows {ℓ : ℕ} (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2309996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    ∃ f ⊆ a, f.Nonempty ∧ a.card ≤ 2^(20*finrank ℝ E)*f.card ∧
      ∀ Y ∈ f, ∀ Z ∈ f, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨X,x,u,sub,n,c,dir,ph,h⟩ := anchored_phase fit big rank p ne hi one mem bad
  let A := fun Y => X⁻¹*Y
  have cheap := (row_afford big rank (blade_dim (E := E))).trans
    (invPower_mono big (by omega : ℓ+4 ≤ 371000))
  have small := invPower_gain big (by omega : (ℓ+3) < (ℓ+4)) (by norm_num : (8:ℝ) ≤ 6000001)
  have margin : invPower t (ℓ+4)+2*(rowLoss (finrank ℝ E):ℝ)⁻¹*finrank ℝ (Blade E) ≤
      ‖frame (rotMean a)‖^2/4 := by
    change _ ≤ meanScore a/4
    linarith only [small.trans hi,cheap]
  obtain ⟨Y,y,w,us,m,e,z⟩ := kernel_rows n (rowLoss_pos _) (invPower_pos big (ℓ+4)).le
    point (fun U => blade (A U)) dir (fun _ _ => point_unit _) (fun _ _ => blade_unit _) margin
  have high (Z : Rot E) (hz : Z ∈ w) :
      1-bias J (Y⁻¹*Z) ≤ invPower t ((ℓ+4+100)+(ℓ+4+100)) := by
    have eq : (A Y)⁻¹*A Z = Y⁻¹*Z := by unfold A; group
    obtain ⟨low,det⟩ := z Z hz
    rw [point,point,frame_pair,← eq] at low
    rw [← eq]
    have m' : (A Y)⁻¹*A Z ∈ L := by rw [eq]; exact mem _ (sub y) _ (sub (us hz))
    exact phase_filter (z := 0) (l := ℓ) (by omega) big p one bad (ctr _ (mem _ x _ (sub y)))
      (ctr _ (mem _ x _ (sub (us hz)))) (ph _ y) (ph _ (us hz)) (h _ y _ (us hz))
      m' (low.trans (le_abs_self _)) ((row_detect big finrank_pos).trans_le det)
  obtain ⟨f,fw,good,bound,gap⟩ := scalar_part (X := Y) big rank p m
    (fun Z hz => (high Z hz).trans (invPower_mono big (by omega)))
  refine ⟨f,fw.trans (us.trans sub),good,?_,gap⟩
  refine (c.trans (Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ bound)))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_succ,rowLoss,← pow_mul,
    show 4*finrank ℝ E*(3+1+1) = 20*finrank ℝ E by ring]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Apply the anchored row estimate at the original dimension. A concentrated set has at most one point per phase label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.concentration
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^2309996 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L)
    (sub : A₀ ⊆ D) (ne : A₀.Nonempty) (hi : invPower t (ℓ+3) ≤ meanScore A₀)
    (uniq : ∀ U ∈ A₀, ∀ V ∈ A₀, NearOn (U⁻¹*V) 1 (r+r) (3*((2:ℝ)^l)⁻¹) → U = V) :
    A₀.card ≤ 2^(20*finrank ℝ E+(l+3)*2) := by
  obtain ⟨F,sf,⟨X,x⟩,count,near⟩ := concentrated_rows fit big rank p.arc.scalar ne hi one
    (fun U u V v => mem U (sub u) V (sub v)) ctr bad
  let f := fun Y : F => X⁻¹*Y.val
  have c (Y : F) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ (sub (sf x)) _ (sub (sf Y.property))
  have h (Y : F) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    close_high J ((near X x Y.val Y.property).trans (by linarith only [invPower_one big 100]))
  obtain ⟨g,num,eq⟩ := p.arc.labels c h
  have inj : Set.InjOn g (univ : Finset F) := by
    intro Y hy W hw e
    have n := eq Y hy W hw e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    exact Subtype.ext (uniq _ (sf Y.property) _ (sf W.property) n)
  rw [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num
  rw [pow_add]
  exact count.trans (Nat.mul_le_mul_left _ num)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A scalar record bounds the exceptional entries in every row. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {a h : ℕ}
omit [DecidableEq (Rot E)]
theorem low_row_mean [Nontrivial E] (X : Rot E)
    (s : Finset (Rot E))
    (few : (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ∑ Y ∈ s, ⟪point X,point Y⟫ ≤ (s.card:ℝ)*(1/50) + h := by
  have z (Y : Rot E) (_ : Y ∈ s) :
      ⟪point X,point Y⟫ ≤ 1/50 + if 1/50 < ⟪point X,point Y⟫ then (1:ℝ) else 0 := by
    split
    · have b := real_inner_le_norm (point X) (point Y)
      rw [point_unit,point_unit] at b
      linarith
    · linarith
  refine (sum_le_sum z).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (Nat.cast_le.mpr few)

theorem mean_by_rows [Nontrivial E]
    (s : Finset (Rot E)) (many : 200*h ≤ s.card)
    (few : ∀ X ∈ s, (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ‖∑ X ∈ s, point X‖ ≤ (s.card:ℝ)/6 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  have g := sum_le_sum (s := s) fun X x => low_row_mean X s (few X x)
  rw [sum_const,nsmul_eq_mul] at g
  have h₁ : (200:ℝ)*h ≤ s.card := by exact_mod_cast many
  exact g.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg s.card)])

variable {P : Submodule ℝ E} {X₀ Y₀ : Rot P} {J : E →L[ℝ] E}

theorem high_lift [Nontrivial E] [Nontrivial P]
    (f : Shadows P.subtypeₗᵢ U X₀ σ) (g : Shadows P.subtypeₗᵢ V Y₀ σ)
    (nn : 0 ≤ σ) (sm : σ ≤ 1/1000) (dim : 500*dR Pᗮ ≤ dR P)
    (q : 1/50 < ⟪point X₀,point Y₀⟫) : 1/100 < bias J (U⁻¹*V) := by
  have r : Shadows P.subtypeₗᵢ (U⁻¹*V) (X₀⁻¹*Y₀) (σ+σ) := f.symm.mul g
  have v := (abs_le.mp (shadows_trace r (by positivity))).1
  have d : dR P + dR Pᗮ = dR E := by
    unfold dR
    exact_mod_cast P.finrank_add_finrank_orthogonal
  rw [point,point,frame_pair,tau_eq,lt_inv_mul_iff₀ dR_pos] at q
  apply lt_of_lt_of_le _ (real_le_bias _ _)
  rw [tau_eq,lt_inv_mul_iff₀ dR_pos]
  linarith only [q,d,dim,v,mul_le_mul_of_nonneg_left sm (dR_nonneg P),dR_nonneg P]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Fine phase labels on the large plane imply the hereditary small-mean test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable [Nontrivial E] {P : Submodule ℝ E} [Nontrivial P]
  {J K : E →L[ℝ] E} {F G B₀ : Finset (Rot P)} {X₀ : Rot P} {ρ τ d : ℝ}

theorem PlaneBounds.row_count
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ F, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (sep : UDSeparated F d) (x : X₀ ∈ F) :
    (F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫).card ≤ 2^((l+3)*2) := by
  let a := F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫
  choose R w h using fun Y : a => lift Y.val (mem_filter.mp Y.property).1
  obtain ⟨V,v,g⟩ := lift _ x
  let f := fun Y : a => V⁻¹ * R Y
  have c (Y : a) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ v _ (w Y)
  have b (Y : a) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    high_lift g (h Y) p.price sm dim (mem_filter.mp Y.property).2
  obtain ⟨q,num,eq⟩ := p.arc.labels c b
  have inj : Function.Injective q := by
    intro Y Z e
    have n := eq Y (mem_univ _) Z (mem_univ _) e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    have a₁ := (p.aligned (w Y) (w Z) (h Y) (h Z) n).trans ok
    exact Subtype.ext (by_contra fun t => (sep _ (mem_filter.mp Y.property).1
      _ (mem_filter.mp Z.property).1 t).not_ge a₁)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at num
  exact num

variable [DecidableEq (Rot P)]

theorem PlaneBounds.sparse
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ B₀^n, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (cheap : (l+3)*2+8 ≤ m) :
    SparseWords B₀ n d (2^m) := by
  intro A a z B b count
  have large : 200*2^((l+3)*2) ≤ B.card := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) cheap).trans count)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  exact mean_by_rows B large (fun _ x =>
    p.row_count dim sm ok (fun _ i => lift _ (a (b i))) (fun _ i _ j => z _ (b i) _ (b j)) x)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Applying the smaller-parameter hypothesis on a common plane, with a return map for the resulting cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)] [Nontrivial P]
variable {I : Type} {F' : I → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq I]
  {H₀ : Subgroup (Rot P)} {R : ∀ i, Rot P → Rot (F' i)} {c : Finset I}
  {C₀ : Finset (Rot P)} {Q₀ T₀ e i t : ℕ} {σ : ℝ}

set_option exponentiation.threshold 25000000

theorem PlaneBounds.induct
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^694900)))
    (act : Actions H₀ R) (sub : ∀ X ∈ C₀, X ∈ H₀)
    (lift : ∀ X ∈ (addInverses C₀)^(2^(t^694900)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i)) (dim : finrank ℝ E ≤ t^3000001)
    (precision : wordEps (t^694900) ≤ wordEps (101*t^694700))
    (price : (l+3)*2 ≤ t^(e+J₁-i))
    (b₁ : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000)
    (ok : wordEps (t^694900) ≤ invPower (t^3000001) 5)
    (cheap : (l+3)*2+8 ≤ t^3000004)
    (sep : UDSeparated C₀ (invPower (t^3000001) 5))
    (many : 2^(t^(e+J₁-i)) ≤ C₀.card)
    (norm : ∀ j ∈ c, ∀ U ∈ H₀, ∀ V ∈ H₀, ud (R j U) (R j V) ≤ ud U V)
    (dims : ∀ j ∈ c, finrank ℝ (F' j) ≤ 2*t^(e-h₁))
    (blocks : c.card ≤ t^(h₁+4-i)) :
    ∃ A : Finset (Rot P), (∀ X ∈ A, X ∈ H₀) ∧
      (∀ X ∈ A, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) ∧
      UDSeparated A (invPower (t^3000001) 5) ∧
      Cluster R c A (1/2000+1/2000) ∧ 2^(t^3000004) < A.card := by
  obtain ⟨one,sym,incl⟩ := addInverses_properties C₀
  obtain ⟨gap,pay⟩ := p.restrictions lift precision price
  have h := addInverses_inside sub
  obtain ⟨A,z,y⟩ := chunk_induction act h one sym big size fund
    (P.finrank_le.trans dim) gap pay (p.sparse b₁ sm ok lift cheap) incl sep many norm dims blocks
  exact ⟨A,fun X x => closed_word h (z x),fun X x => lift _ (z x),y⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Combine approximate kernels on the common invariant summands and return a large separated cluster to the original dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot P)] [Nontrivial P] {Q₀ T₀ e i : ℕ}

set_option maxHeartbeats 600000 in
theorem PlaneBounds.no_cluster
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^694900)))
    (f : Spectrum.Selection (angleValues N) g (t^(e-h₁)) c)
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (lift : ∀ X ∈ (addInverses B₀)^(2^(t^694900)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i)) (dim : finrank ℝ E ≤ t^3000001)
    (precision : wordEps (t^694900) ≤ wordEps (101*t^694700))
    (price : (l+3)*2 ≤ t^(e+J₁-i))
    (sep : UDSeparated B₀ (invPower (t^3000001) 5))
    (blocks : c.card ≤ t^(h₁+4-i))
    (code : 1000000*r ≤ finrank ℝ E) (tiny : σ ≤ 1/1000)
    (fit : 2*σ+1/1000 ≤ 1/2) (ok : wordEps (t^694900) ≤ invPower (t^3000001) 5)
    (test : 4*(dR E*invPower t (ℓ+3)) ≤ (c.card:ℝ)*(t^(e-h₁):ℕ))
    (cheap : 20*finrank ℝ E+(l+3)*2 ≤ t^3000004)
    (room : ℓ+8 < 311577) (rank : t^2309996 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    B₀.card < 2^(t^(e+J₁-i)) := by
  by_contra! many
  have dimP : 500*dR Pᗮ ≤ dR P := by
    have z := p.plane.codim
    have x := P.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (by omega : 500*finrank ℝ Pᗮ ≤ finrank ℝ P)
  have cheap' : (l+3)*2+8 ≤ t^3000004 := by have dp : 0 < finrank ℝ E := finrank_pos; omega
  obtain ⟨A,a,y,v,z,n⟩ := p.induct (actions_inside (axesIn N c)) sub lift big size fund dim precision price dimP tiny ok cheap' sep many (c := univ)
    (fun j _ => action_metric j)
    (fun j _ => (axesIn_rank N j).le.trans (f.dims _ j.property).2) (by
      rw [card_univ,Fintype.card_coe]
      exact blocks)
  have nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) n)
  obtain ⟨B,b,eq,ne,mass,u⟩ := p.return_cluster f fit ok nonempty a y v z
  have hi : invPower t (ℓ+3) ≤ meanScore B := by
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (test.trans mass)
      (by norm_num : (0:ℝ) < 4)) dR_pos
  have tb : 6000001 ≤ t :=
    (by decide : 6000001 ≤ 2^23).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : 23 ≤ k)).trans big)
  have q := p.concentration room tb rank one mem ctr bad b ne hi u
  rw [eq] at q
  exact n.not_ge (q.trans (Nat.pow_le_pow_right (by decide) cheap))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Dimension and scale inequalities for the inductive conjugacy-cell bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {t e i l d q k Q₀ T₀ : ℕ} {ξ χ ω σ w : ℝ}

set_option exponentiation.threshold 25000000

structure SummandBudget (t e i K₁ h₁ J₁ p₁ d r l q : ℕ) (ε σ ω ξ χ g w : ℝ) : Prop where
  small : ε < 1
  trace : (d:ℝ)*((t^K₁:ℕ)*(2*ε)+(t^K₁:ℕ)*(2*ε)) + (160:ℝ)*r ≤ χ
  trim : ((t^K₁:ℕ):ℝ)*χ^2 ≤ (d:ℝ)^2
  cost : 16*((t^K₁:ℕ):ℝ)^2*w ≤ 1
  cover : 384*d*p₁ < t^(e-h₁)*t^K₁
  pos : 0 < g
  span : (d:ℝ)*g ≤ w
  many : 4*(160*r) + 8*q*t^(e-h₁) ≤ 3*d
  fit : (d:ℝ)^2 * (g⁻¹ * (9*ε)) ≤ ξ
  pinch : q*(2*ξ) ≤ 1/2
  price : 2*ε+4*q*ξ ≤ ω
  nn : 0 ≤ ω
  single : ω ≤ σ
  length : ((2^(t^694900):ℕ):ℝ)*ω ≤ σ
  precision : wordEps (t^694900) ≤ wordEps (101*t^694700)
  labels : (l+3)*2 ≤ t^(e+J₁-i)
  blocks : q ≤ t^(h₁+4-i)
  codim : 1000000*r ≤ d
  tiny : σ ≤ 1/1000
  relax : 2*σ+1/1000 ≤ 1/2
  slack : wordEps (t^694900) ≤ invPower (t^3000001) 5
  test : 4*((d:ℝ)*invPower t (i-3+3)) ≤ (q:ℝ)*(t^(e-h₁):ℕ)
  cheap : 20*d+(l+3)*2 ≤ t^3000004
  room : (i-3)+8 < 311577
  rank : t^2309996 ≤ d
  hi : d ≤ t^3000001

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
