/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotOneRemoval
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.IntervalPilotTierFit
public import PowerGap.Means
public import PowerGap.PilotPrelude

/-! Iterate the contraction and control the absolute error and the fixation cost separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem first_scalar (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem repeat_removal (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 20759) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*(tower t 20640)⁻¹ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)))
  | succ q ih =>
    let B := tower t 5
    have bigB : 3 ≤ B := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have dp := inv_nonneg.mpr (tower_pos t 20640).le
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := one_removal b c a prep ord stable kill spread captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L.add_mem h (L.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B^q*(B*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

theorem removal_total (big : 6000001 ≤ t) :
    (tower t 5)^(2*t^20640) ≤ tower t 20646 := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    (pow_succ' t (5+20640)).symm.le)

theorem removal_rem (t : ℕ) : (2/3:ℝ)^(2*t^20640) ≤ (tower t 20640)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem approximation (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 20646 * ε ≤ blockTrack t i h*tower t 20759) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H (tower t 20646*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 4*(tower t 20640)⁻¹ := by
  have f := mul_le_mul_of_nonneg_right (removal_total big) p
  obtain ⟨H,m,n,u,w⟩ := repeat_removal b c a prep ord stable kill spread captures norm fix p _ (f.trans cost)
  exact ⟨H,m,n,fun V hV => (u V hV).trans f,by linarith only [w,removal_rem t]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Approximate an almost fixed tensor outside the common exceptional subspace by pair insertions of shorter almost fixed tensors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_count (big : 6000001 ≤ t) (ord : Fintype.card I ≤ t^20530)
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 20540 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t 20530 := Nat.cast_le.mpr ord
  refine le_trans ?_ (power_gain big (by decide : 20530 < 20540) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_wide (big : 6000001 ≤ t) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t (powerLength t (finrank ℝ E)+20) := Nat.cast_le.mpr ord
  rw [spread_degree_sq]
  refine le_trans ?_ (power_gain big (by omega : powerLength t (finrank ℝ E)+20 < powerLength t (finrank ℝ E)+40) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem pair_resolution (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 20646*ε ≤ blockTrack t i h*tower t 20759) :
    ∃ X : Pieces I D J K,
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X)‖ ≤ 4*(tower t 20640)⁻¹ ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*(tower t 20646*ε) := by
  have small := (unit_wide big ord J K).trans (twice_room big a.rank)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^287396).trans_le a.rank
  have sp := assembly_twice b c a.units pos small big a.rank (unit_wide big ord J K)
  obtain ⟨H,⟨X,rfl⟩,bound,move,error⟩ := approximation b c a prep ord
    (inserts_stable b c a.left a.right) (fun _ => inserts_orth b c) sp captures norm fix p cost
  refine ⟨X,error,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Projecting in any chosen slot acts dually on that coordinate of every product tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable (Q : Submodule ℝ E)

def projSlot (j : I) (T : F) : F :=
  (focusAt b c j).symm (firstOp Q.starProjection (focusAt b c j T))

omit [FiniteDimensional ℝ F] in
theorem proj_slot_dist (j : I) (T W : F) :
    ‖projSlot b c Q j T - projSlot b c Q j W‖ ≤ ‖T-W‖ := by
  rw [projSlot,projSlot,← map_sub,LinearIsometryEquiv.norm_map,← first_sub,← map_sub]
  exact (first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)

omit [FiniteDimensional ℝ F] in
theorem proj_slot_loss (j : I) (T : F) :
    ‖T-projSlot b c Q j T‖ = ‖firstOp Qᗮ.starProjection (focusAt b c j T)‖ := by
  rw [← (focusAt b c j).norm_map (T - _),map_sub,projSlot,LinearIsometryEquiv.apply_symm_apply,
    first_orth]

theorem first_pure (Q : Submodule ℝ E) (x : E) (w : F) :
    firstOp Q.starProjection (x ⊗ₜ[ℝ] w) = Q.starProjection x ⊗ₜ[ℝ] w := by
  apply mat_injective
  ext y
  rw [first_apply,mat_pure,mat_pure,InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,map_smul]

omit [FiniteDimensional ℝ F] in
theorem proj_slot_test (j : I) (T : F) (z : I → E) :
    ⟪projSlot b c Q j T,mono b c z⟫ =
      ⟪T,mono b c (Function.update z j (Q.starProjection (z j)))⟫ := by
  rw [← (focusAt b c j).inner_map_map (projSlot _ _ _ _ _) _,projSlot,
    LinearIsometryEquiv.apply_symm_apply,first_move,focus_pure,first_pure,
    ← (focusAt b c j).inner_map_map T _,focus_pure,Function.update_self]
  have e : (fun i : {i // i ≠ j} => Function.update z j (Q.starProjection (z j)) i) =
      fun i : {i // i ≠ j} => z i := by
    funext i
    exact Function.update_of_ne i.prop _ _
  rw [e]

omit [FiniteDimensional ℝ F] in
theorem proj_slots (T : F) (s : Finset I) :
    ∃ X : F, ‖T-X‖ ≤ ∑ i ∈ s, ‖firstOp Qᗮ.starProjection (focusAt b c i T)‖ ∧
      ∀ z : I → E, ⟪X,mono b c z⟫ =
        ⟪T,mono b c (fun i => if i ∈ s then Q.starProjection (z i) else z i)⟫ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,by simp,fun _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨Y,d,u⟩ := ih
    refine ⟨projSlot b c Q j Y,?_,fun z => ?_⟩
    · rw [sum_insert hj,← proj_slot_loss]
      exact (norm_sub_le_norm_sub_add_norm_sub T (projSlot b c Q j T) _).trans
        (add_le_add le_rfl ((proj_slot_dist _ _ _ _ _ _).trans d))
    rw [proj_slot_test,u]
    congr 2
    funext i
    by_cases e : i = j
    · subst i; simp [hj]
    simp [e]

variable [DecidableEq D]

theorem telescope_slots (v : ∀ x ∈ Q, V x = x) (T : F) :
    ‖T-liftRot b c V T‖ ≤ ∑ j,
      ‖firstOp Qᗮ.starProjection (focusAt b c j (T-liftRot b c V T))‖ := by
  obtain ⟨X,d,u⟩ := proj_slots b c Q (T-liftRot b c V T) univ
  have e (x : I → D) : ⟪X,c x⟫ = 0 := by
    rw [← mono_basis b c x,u]
    simp only [mem_univ,ite_true]
    let z := fun i => Q.starProjection (b (x i))
    have h : liftRot b c V (mono b c z) = mono b c z := by
      rw [lift_pure]
      exact congrArg (mono b c) (funext fun i => v _ (Q.orthogonalProjectionOnto _).prop)
    change ⟪_ - _,mono b c z⟫ = _
    rw [inner_sub_left]
    have t := (liftRot b c V).inner_map_map T (mono b c z)
    rw [h] at t
    rw [t,sub_self]
  have z : X = 0 := by
    rw [← c.sum_repr' X]
    exact sum_eq_zero fun i _ => by rw [real_inner_comm,e,zero_smul]
  rwa [z,sub_zero] at d

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A rotation fixing the exceptional space can only move the surviving component through the motion of its lower order pieces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable (Q : Submodule ℝ E)

theorem fixed_proj (v : ∀ x ∈ Q, V x = x) :
    Q.starProjection * op V = op V * Q.starProjection := by
  ext x
  change Q.starProjection (V x) = V (Q.starProjection x)
  rw [v _ (show Q.starProjection x ∈ Q from (Q.orthogonalProjectionOnto x).prop)]
  apply eq_starProjection_of_mem_of_inner_eq_zero (Q.orthogonalProjectionOnto x).prop
  intro y hy
  rw [inner_sub_left]
  have k := V.inner_map_map x y
  rw [v y hy] at k
  rw [k,← inner_sub_left]
  exact starProjection_inner_eq_zero _ _ hy

theorem fixed_complement (v : ∀ x ∈ Q, V x = x) (W : Rot F) (T : E ⊗[ℝ] F) :
    firstOp Qᗮ.starProjection (congrIsometry V W T) =
      congrIsometry V W (firstOp Qᗮ.starProjection T) := by
  apply sub_eq_zero.mp
  rw [first_interchange,opposite,fixed_proj Q v,sub_self]
  apply mat_injective
  ext y
  rw [first_apply,map_zero]
  rfl

variable [DecidableEq D]

theorem assembly_motion (j : J*op V = op V*J) (k : K*op V = op V*K)
    (X : Pieces I D J K) {r : ℝ}
    (h : ∀ q, ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ r) :
    ‖assemble b c J K X - rotateFirst b c V (assemble b c J K X)‖ ≤
        (Fintype.card (I × UnitIndex J K):ℝ)*r := by
  rw [assembly_rotate b c j k,← map_sub]
  change ‖∑ q, insertPair b c q.1 (unitTensor J K q.2) ((X-rotatedParts b V X) q)‖ ≤ _
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun q _ => by rw [insert_norm,unit_norm,mul_one]; exact h q

theorem part_motion (v : ∀ x ∈ Q, V x = x) {T H : E ⊗[ℝ] F} {δ r : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ r) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+r := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-H)-g (T-H) + (H-g H) := by rw [map_sub]; abel
  change ‖firstOp Qᗮ.starProjection (T-g T)‖ ≤ _
  rw [eq,first_sum,first_sub]
  have k : firstOp Qᗮ.starProjection (g (T-H)) = g (firstOp Qᗮ.starProjection (T-H)) :=
    fixed_complement Q v _ _
  rw [k,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    ((first_contract _ _).trans h))
  rw [g.norm_map]
  exact add_le_add e e

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Conversion between powers of the tensor error scales. -/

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

variable {t i h q n m : ℕ} {ε : ℝ}

theorem tensor_power (big : 6000001 ≤ t) {a b c : ℕ}
    (dim : q ≤ t^b) (le : a+b ≤ c) : (tower t a)^q ≤ tower t c := by
  refine (pow_le_pow_right₀ (tower_one _ _) dim).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Partial rotations and the cardinality of the remaining slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 1200000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

structure Admissible (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (V : Rot E) : Prop where
  left : J * op V = op V * J
  right : K * op V = op V * K
  fix : ∀ x ∈ Q, V x = x

theorem tail_card {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Fintype.card {i // i ≠ j} < Fintype.card I := by
  rw [Fintype.card_subtype,← card_univ]
  exact card_lt_card (filter_ssubset.mpr ⟨j,mem_univ _,by simp⟩)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A finite weighted average of product tensors is almost fixed by every letter used for the comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {z w : I → E} {δ ρ ε β : ℝ} {law : Law E} {S : Finset (Rot E)}

def productAt (z : I → E) (U : Rot E) := mono b c (fun i => U (z i))

theorem productAt_bound (n : ∀ i, ‖z i‖ ≤ 1) (U : Rot E) : ‖productAt b c z U‖ ≤ 1 := by
  rw [productAt,mono_norm]
  simp only [U.norm_map]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => n i)).trans_eq (by simp)

theorem productAt_move (n : ∀ i, ‖z i‖ ≤ 1) {U W : Rot E} (rp : 0 ≤ ρ)
    (close : ‖op U - op W‖ ≤ ρ) :
    ‖productAt b c z U-productAt b c z W‖ ≤
      Fintype.card (I → D) * (Fintype.card I * ρ) := by
  apply onb_bound c
  intro x
  rw [real_inner_comm,inner_sub_left,productAt,productAt,mono_entry,mono_entry]
  have small (v : E) (i : I) : |⟪v,b (x i)⟫| ≤ ‖v‖ :=
    inner_estimate _ (b.orthonormal.norm_eq_one _).le
  have e := product_change univ
    (fun i => ⟪U (z i),b (x i)⟫) (fun i => ⟪W (z i),b (x i)⟫)
    rp zero_le_one (fun i => (small _ i).trans ((U.norm_map _).le.trans (n i)))
      (fun i => (small _ i).trans ((W.norm_map _).le.trans (n i))) fun i => by
        rw [← inner_sub_left,one_mul]
        exact (small _ _).trans (((op U-op W).le_opNorm (z i)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (n i)).trans close))
  rwa [card_univ,one_pow,mul_one] at e

theorem mean_norm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Rot E → G}
    (law : Law E) (n : ∀ X, ‖f X‖ ≤ 1) : ‖law.mean f‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum ?_).trans_eq law.total
  intro x hx
  rw [norm_smul,Real.norm_of_nonneg (law.pos x hx)]
  exact mul_le_of_le_one_right (law.pos _ hx) (n _)

variable [DecidableEq D] [FiniteDimensional ℝ F]

theorem productAt_fixed (n : ∀ i, ‖z i‖ ≤ 1) (v : V ∈ S) (ep : 0 ≤ ε)
    (rp : 0 ≤ ρ) (h : law.Compares S ρ ε β) :
    ‖law.mean (productAt b c z) - liftRot b c V (law.mean (productAt b c z))‖ ≤
      2*ε+(1+ε)*(Fintype.card (I → D)*(Fintype.card I*ρ))+2*β := by
  rw [norm_sub_rev]
  exact h.fixed ep v (productAt_bound b c n) (fun _ _ => productAt_move b c n rp)
    (by positivity) (liftRot b c V).toLinearEquiv.toLinearMap fun U => by
      change liftRot b c V (mono b c _) = mono b c _
      rw [lift_pure]
      rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bounds for the single finite average that will serve simultaneously in all tensor orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t i h q n m : ℕ} {ε : ℝ}

theorem track_positive (big : 6000001 ≤ t) (i h : ℕ) : 0 < blockTrack t i h :=
  (block_δ big i).trans_le (block_base big i h)

theorem track_box (big : 6000001 ≤ t) (i h : ℕ) :
    2+blockTrack t i h ≤ tower t 287363*blockTrack t i h := by
  have p := track_positive big i h
  have v := stage_total big
  have e := tensor_power (a := 20850) (c := 287363) big v (by decide)
  have k : 3 ≤ tower t 287363*blockTrack t i h := by
    refine le_trans ?_ (mul_le_mul e (block_base big i h) (block_δ big i).le (tower_pos _ _).le)
    change 3 ≤ (tower t 20850)^(stageCount t+2) * gap _ (tower t 20850) i
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 287363 (by decide)) p.le
  linarith only [k,w]

theorem design_fee (big : 6000001 ≤ t) (dim : n ≤ t^300001) :
    2*(↑(t^287363*n^2+0+1:ℕ):ℝ) * tower t 20725 ≤ tower t 20740 := by
  let B := tower t 20725
  have p : 1 ≤ B := tower_one _ _
  have g : 4 ≤ B := le_trans (by norm_num) (tower_big big _ (by decide))
  have l : (↑(t^287363:ℕ):ℝ) ≤ B :=
    projected_dim big (Nat.pow_le_pow_right (by omega) (by decide : 287363 ≤ 300001)) _ (by decide)
  have n' : (n:ℝ) ≤ B := projected_dim big dim _ (by decide)
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow n]
  have k := (mul_le_mul l (pow_le_pow_left₀ (by positivity) n' 2)
    (by positivity) (zero_le_one.trans p)).trans_eq (pow_succ' _ 2).symm
  change (↑(t^287363:ℕ):ℝ)*(n:ℝ)^2 ≤ B^3 at k
  calc
    _ ≤ B^4*B := by
      apply mul_le_mul_of_nonneg_right _ (tower_pos _ _).le
      rw [pow_succ' B 3]
      linarith only [k,one_le_pow₀ p (n := 3),mul_le_mul_of_nonneg_right g
        (show 0 ≤ B^3 by positivity)]
    _ = B^5 := (pow_succ _ _).symm
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem design_precision (big : 6000001 ≤ t) (dim : n ≤ t^300001) (ord : q ≤ t^20530)
    (i h : ℕ) :
    (n:ℝ)^q * (q*blockTrack t i h) ≤ blockTrack t i h * tower t 20740 := by
  have e := array_size big dim ord
  have v : (q:ℝ) ≤ tower t 20540 :=
    (Nat.cast_le.mpr ord).trans (polynomial_le_tower big (by decide) _ (by decide))
  rw [mul_comm _ (blockTrack t i h),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (track_positive big _ _).le
  exact (mul_le_mul e v (by positivity) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem design_small (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h*tower t 20740 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 20740 ≤ 20760))
    (track_positive big i h).le).trans ((test_small big hi st).trans ?_)
  exact inv_le_one_of_one_le₀ (tower_one _ _)

theorem design_move (big : 6000001 ≤ t) (i h : ℕ) (sm : ε ≤ 1)
    (e : ε = blockTrack t i h*tower t 20740) {δ : ℝ} (d : δ ≤ ε) :
    2*ε+(1+ε)*δ+2*ε ≤ blockTrack t i h*tower t 20750 := by
  have p := track_positive big i h
  have ep : 0 ≤ ε := (mul_nonneg p.le (tower_pos _ _).le).trans e.ge
  have v : 6*ε ≤ blockTrack t i h*tower t 20750 := by
    rw [e,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have b : 6 ≤ tower t 20740 := le_trans (by norm_num) (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  linarith only [v,mul_le_mul_of_nonneg_left d (show 0 ≤ 1+ε by linarith),
    mul_le_mul_of_nonneg_right sm ep]

theorem integral_step (p : 0 < ε) (sm : ε ≤ 1) :
    ∃ j : ℕ, 1 ≤ (j:ℝ)*ε ∧ (j:ℝ)*ε ≤ 2 := by
  refine ⟨⌊ε⁻¹⌋₊+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  have m := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr p.le)) p.le
  have k := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ε⁻¹).le p.le
  rw [inv_mul_cancel₀ p.ne'] at k m
  exact ⟨k,by linarith⟩

theorem design_length (big : 6000001 ≤ t) (dim : n ≤ t^300001) (i h : ℕ)
    (step : (q:ℝ)*(blockTrack t i h*tower t 20740) ≤ 2) :
    let L := t^287363*n^2+0+1
    (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 20725)⁻¹ ∧ q*L ≤ 2^(t^287363) := by
  intro L
  have p := track_positive big i h
  have width : (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 20725)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    apply le_of_mul_le_mul_right _ (tower_pos t 20740)
    calc
      _ = (q*(blockTrack t i h*tower t 20740))*(L*tower t 20725) := by rw [Nat.cast_mul]; ring
      _ ≤ 2*(L*tower t 20725) :=
        mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
      _ ≤ _ := by rw [← mul_assoc,one_mul]; exact design_fee big dim
  refine ⟨width,?_⟩
  have le : (↑(q*L:ℕ):ℝ) ≤ tower t 287363 := by
    apply le_of_mul_le_mul_right _ p
    exact width.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+blockTrack t i h).trans (track_box big i h)))
  exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_pow (2:ℕ),Nat.cast_ofNat]; exact le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t q n m r : ℕ} {ε : ℝ}

def pathLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 20640)⁻¹+(5/6)^r)

def slotCost (m : ℕ) : ℝ := 16+36*(m:ℝ)

theorem path_min (t q r : ℕ) : (tower t 20640)⁻¹ ≤ pathLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem path_positive (t q r : ℕ) : 0 < pathLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (path_min _ _ _)

theorem path_recur (t q r : ℕ) :
    (5/6:ℝ)*pathLoss t q r ≤ pathLoss t q (r+1) := by
  rw [pathLoss,pathLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 20640)]

theorem path_pay (t q r m : ℕ) :
    2*(tower t 20640)⁻¹+(m:ℝ)*(6*pathLoss t q (r+1))+
      2/3*(slotCost m*pathLoss t q r) ≤ slotCost m*pathLoss t q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost; positivity
  have a := mul_le_mul_of_nonneg_left (path_recur t q r) u
  unfold slotCost at a ⊢
  linarith only [a,path_min t q (r+1),path_positive t q (r+1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (path_positive t q (r+1)).le]

theorem path_start (t q m : ℕ) : 2 ≤ slotCost m*pathLoss t q 0 := by
  have a : 1 ≤ pathLoss t q 0 := by
    rw [pathLoss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tower_one _ _))
      (le_add_of_nonneg_left (inv_nonneg.mpr (tower_pos _ _).le))
  have k : 2 ≤ slotCost m := by unfold slotCost; linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact k.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans k) a)

theorem path_spend (big : 6000001 ≤ t) (dim : n ≤ t^20530)
    (parts : (m:ℝ) ≤ power t 20540) (q r : ℕ) :
    n*(slotCost m*pathLoss t q r) ≤ pathLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have dn : (n:ℝ) ≤ tower t 4 :=
    projected_dim big (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have dm : (m:ℝ) ≤ tower t 4 := parts.trans (polynomial_le_tower big (by decide) _ (by decide))
  have f : slotCost m ≤ (tower t 4)^2 := by
    unfold slotCost
    nlinarith only [dm,b,w]
  have k := (mul_le_mul dn f (show 0 ≤ slotCost m by unfold slotCost; positivity)
    (tower_pos _ _).le).trans ((pow_succ' _ 2).symm.le.trans
      (tower_raise big (by decide : 4 < 5) (by omega)))
  rw [← mul_assoc,show pathLoss t (q+1) r = tower t 5*pathLoss t q r by
    simp only [pathLoss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right k (path_positive _ _ _).le

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform control with a remaining allowance of repetitions shared by all lower tensor orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 1500000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

def PathMove (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (V : Rot E) (t i h q : ℕ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ q →
    ∀ (r : ℕ) (X : F), ‖X‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
    (tower t 5)^r*ε ≤ blockTrack t i h*tower t 20759 →
    (∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ ε) →
    ‖X - liftRot b c V X‖ ≤ pathLoss t q r

omit [FiniteDimensional ℝ E] in
theorem PathMove.six (prev : PathMove b s U V t i h q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (r : ℕ) (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (pay : (tower t 5)^r*ε ≤ blockTrack t i h*tower t 20759)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ 2*ε) :
    ‖X - liftRot b c V X‖ ≤ 6*pathLoss t q r := by
  have y : ‖(1/6:ℝ) • X‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]; linarith
  have e := prev c ord r _ y ε ep pay fun W hW => by
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [fix W hW,ep]
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)] at e
  linarith only [e]

theorem path_zero (v : Admissible Q J K V) :
    PathMove b s U V t i h 0 := by
  intro I F _ _ _ _ _ c ord r X _ _ _ _ _
  have z : (univ : Finset I) = ∅ := Finset.card_eq_zero.mp (by rw [card_univ]; omega)
  apply (telescope_slots b c Q v.fix X).trans
  rw [z,sum_empty]
  exact (path_positive _ _ _).le

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One projection creates lower-order pieces and a remainder of norm at most two thirds. Only the remainder needs more precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem pair_branch (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 20759) :
    ∃ (X : Pieces I D J K) (W : E ⊗[ℝ] F),
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X-W)‖ ≤ (tower t 20640)⁻¹ ∧
      ‖W‖ ≤ 2/3 ∧ InPlace b c s U W (tower t 5*ε/4) ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*ε := by
  have small := (unit_wide big ord J K).trans (twice_room big a.rank)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^287396).trans_le a.rank
  have sp := assembly_twice b c a.units pos small big a.rank (unit_wide big ord J K)
  obtain ⟨H,W,⟨X,rfl⟩,bound,move,smallW,fixedW,error⟩ := one_removal b c a prep ord
    (inserts_stable b c a.left a.right) (fun _ => inserts_orth b c) sp captures norm fix p cost
  refine ⟨X,W,error,smallW,fixedW,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
