/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPartialMotion
public import PowerGap.Means
public import PowerGap.PilotPrelude

/-! A finite weighted average of product tensors is almost fixed by every letter used for the comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Bounds for the single finite average that will serve simultaneously in all tensor orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i h q n m : ℕ} {ε : ℝ}

theorem track_positive (big : 6000001 ≤ t) (i h : ℕ) : 0 < blockTrack t i h :=
  (block_δ big i).trans_le (block_base big i h)

theorem track_box (big : 6000001 ≤ t) (i h : ℕ) :
    2+blockTrack t i h ≤ tower t 2579963*blockTrack t i h := by
  have p := track_positive big i h
  have v := stage_total big
  have e := tensor_power (a := 319050) (c := 2579963) big v (by decide)
  have k : 3 ≤ tower t 2579963*blockTrack t i h := by
    refine le_trans ?_ (mul_le_mul e (block_base big i h) (block_δ big i).le (tower_pos _ _).le)
    change 3 ≤ (tower t 319050)^(reservedStages t+2) * gap _ (tower t 319050) i
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 2579963 (by decide)) p.le
  linarith only [k,w]

theorem design_fee (big : 6000001 ≤ t) (dim : n ≤ t^3000001) :
    2*(↑(t^2579963*n^2+0+1:ℕ):ℝ) * tower t 318925 ≤ tower t 318940 := by
  let B := tower t 318925
  have p : 1 ≤ B := tower_one _ _
  have g : 4 ≤ B := le_trans (by norm_num) (tower_big big _ (by decide))
  have l : (↑(t^2579963:ℕ):ℝ) ≤ B :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by decide : 2579963 ≤ 3000001)) _ (by decide)
  have n' : (n:ℝ) ≤ B := strong_dim big dim _ (by decide)
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow n]
  have k := (mul_le_mul l (pow_le_pow_left₀ (by positivity) n' 2)
    (by positivity) (zero_le_one.trans p)).trans_eq (pow_succ' _ 2).symm
  change (↑(t^2579963:ℕ):ℝ)*(n:ℝ)^2 ≤ B^3 at k
  calc
    _ ≤ B^4*B := by
      apply mul_le_mul_of_nonneg_right _ (tower_pos _ _).le
      rw [pow_succ' B 3]
      linarith only [k,one_le_pow₀ p (n := 3),mul_le_mul_of_nonneg_right g
        (show 0 ≤ B^3 by positivity)]
    _ = B^5 := (pow_succ _ _).symm
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem design_precision (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (ord : q ≤ t^318730)
    (i h : ℕ) :
    (n:ℝ)^q * (q*blockTrack t i h) ≤ blockTrack t i h * tower t 318940 := by
  have e := array_size big dim ord
  have v : (q:ℝ) ≤ tower t 318740 :=
    (Nat.cast_le.mpr ord).trans (polynomial_le_tower big (by decide) _ (by decide))
  rw [mul_comm _ (blockTrack t i h),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (track_positive big _ _).le
  exact (mul_le_mul e v (by positivity) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem design_small (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h*tower t 318940 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 318940 ≤ 318960))
    (track_positive big i h).le).trans ((test_small big hi st).trans ?_)
  exact inv_le_one_of_one_le₀ (tower_one _ _)

theorem design_move (big : 6000001 ≤ t) (i h : ℕ) (sm : ε ≤ 1)
    (e : ε = blockTrack t i h*tower t 318940) {δ : ℝ} (d : δ ≤ ε) :
    2*ε+(1+ε)*δ+2*ε ≤ blockTrack t i h*tower t 318950 := by
  have p := track_positive big i h
  have ep : 0 ≤ ε := (mul_nonneg p.le (tower_pos _ _).le).trans e.ge
  have v : 6*ε ≤ blockTrack t i h*tower t 318950 := by
    rw [e,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have b : 6 ≤ tower t 318940 := le_trans (by norm_num) (tower_big big _ (by decide))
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

theorem design_length (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (i h : ℕ)
    (step : (q:ℝ)*(blockTrack t i h*tower t 318940) ≤ 2) :
    let L := t^2579963*n^2+0+1
    (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 318925)⁻¹ ∧ q*L ≤ 2^(t^2579963) := by
  intro L
  have p := track_positive big i h
  have width : (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 318925)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    apply le_of_mul_le_mul_right _ (tower_pos t 318940)
    calc
      _ = (q*(blockTrack t i h*tower t 318940))*(L*tower t 318925) := by rw [Nat.cast_mul]; ring
      _ ≤ 2*(L*tower t 318925) :=
        mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
      _ ≤ _ := by rw [← mul_assoc,one_mul]; exact design_fee big dim
  refine ⟨width,?_⟩
  have le : (↑(q*L:ℕ):ℝ) ≤ tower t 2579963 := by
    apply le_of_mul_le_mul_right _ p
    exact width.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+blockTrack t i h).trans (track_box big i h)))
  exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_pow (2:ℕ),Nat.cast_ofNat]; exact le)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q n m r : ℕ} {ε : ℝ}

def pathLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 318840)⁻¹+(5/6)^r)

def slotCost (m : ℕ) : ℝ := 16+36*(m:ℝ)

theorem path_min (t q r : ℕ) : (tower t 318840)⁻¹ ≤ pathLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem path_positive (t q r : ℕ) : 0 < pathLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (path_min _ _ _)

theorem path_recur (t q r : ℕ) :
    (5/6:ℝ)*pathLoss t q r ≤ pathLoss t q (r+1) := by
  rw [pathLoss,pathLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 318840)]

theorem path_pay (t q r m : ℕ) :
    2*(tower t 318840)⁻¹+(m:ℝ)*(6*pathLoss t q (r+1))+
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

theorem path_spend (big : 6000001 ≤ t) (dim : n ≤ t^318730)
    (parts : (m:ℝ) ≤ power t 318740) (q r : ℕ) :
    n*(slotCost m*pathLoss t q r) ≤ pathLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have dn : (n:ℝ) ≤ tower t 4 :=
    strong_dim big (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Uniform control with a remaining allowance of repetitions shared by all lower tensor orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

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
    (tower t 5)^r*ε ≤ blockTrack t i h*tower t 318959 →
    (∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ ε) →
    ‖X - liftRot b c V X‖ ≤ pathLoss t q r

omit [FiniteDimensional ℝ E] in
theorem PathMove.six (prev : PathMove b s U V t i h q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (r : ℕ) (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (pay : (tower t 5)^r*ε ≤ blockTrack t i h*tower t 318959)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! One projection creates lower-order pieces and a remainder of norm at most two thirds. Only the remainder needs more precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem pair_branch (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 318959) :
    ∃ (X : Pieces I D J K) (W : E ⊗[ℝ] F),
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X-W)‖ ≤ (tower t 318840)⁻¹ ∧
      ‖W‖ ≤ 2/3 ∧ InPlace b c s U W (tower t 5*ε/4) ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*ε := by
  have small := (unit_wide big ord J K).trans (twice_room big a.rank)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^2579996).trans_le a.rank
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Motion of the remainder is measured at the same distinguished slot. The number of slots is paid only when the order drops. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [Finite A] [DecidableEq (Rot E)] in
theorem branch_motion {V : Rot E} (v : ∀ x ∈ Q, V x = x) {δ a u : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ a)
    (w : ‖firstOp Qᗮ.starProjection ((3/2:ℝ) • W-rotateFirst b c V ((3/2:ℝ) • W))‖ ≤ u) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+a+2/3*u := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-W-g (T-W)) + (W-g W) := by rw [map_sub]; abel
  rw [show T-rotateFirst b c V T = _ from eq,first_sum]
  have y : T-H-W = T-W-H := by abel
  rw [y] at e
  apply (norm_add_le _ _).trans
  refine add_le_add (part_motion b c Q v e h) ?_
  rw [map_smul,← smul_sub,first_scalar,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)] at w
  unfold g
  linarith only [w]

variable {V : Rot E} {q : ℕ}

theorem branch_estimate (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (v : Admissible Q J K V) (ord : Fintype.card I ≤ q) (size : q ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) (n : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε)
    (p : 0 ≤ ε) (r : ℕ)
    (cost : (tower t 5)^r*ε ≤ blockTrack t i h*tower t 318959) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*pathLoss t q r := by
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b c V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (path_start _ _ _)))
  | succ r ih =>
    have ep := mul_nonneg (tower_pos t 5).le p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have le := le_mul_of_one_le_left ep (one_le_pow₀ (tower_one t 5) (n := r))
    obtain ⟨X,W,e,m,f,z⟩ := pair_branch b c a prep (ord.trans size) captures n fix p (le.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (tower t 5*ε) := by
      intro R hR
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have step := assembly_motion b c v.left v.right X
      (r := 6*pathLoss t q (r+1)) (fun j => prev.six b _ ((tail_card j.1).le.trans ord)
        _ _ (z j).1 p cost (z j).2)
    exact (branch_motion b c v.fix e step tail).trans (path_pay _ _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_step [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q+1 ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) : PathMove b s U V t i h (q+1) := by
  intro I F _ _ _ _ _ c ord r X n ε ep cost fix
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 318740 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (unit_count big (size.trans (moment_order_le big _)) J K)
  apply le_trans _ (path_spend big (size.trans (moment_order_le big _)) k q r)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  apply (branch_estimate b (tails j D) a prep captures v under (by omega) prev
    (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
  refine mul_le_mul_of_nonneg_right ?_ (path_positive _ _ _).le
  rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))

theorem path_move [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q ≤ momentOrder t (finrank ℝ E)) :
    PathMove b s U V t i h q := by
  induction q with
  | zero => exact path_zero b v
  | succ _ ih => exact path_step b a prep captures v qmax (ih (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_ready (big : 6000001 ≤ t) {ε : ℝ}
    (p : 0 ≤ ε) (use : ε ≤ blockTrack t i h*tower t 318950) :
    (tower t 5)^(4*t^318840)*ε ≤ blockTrack t i h*tower t 318959 := by
  have d : 4*t^318840 ≤ t^318841 := by
    rw [pow_succ' t 318840]
    exact Nat.mul_le_mul_right _ (by omega)
  have k := tensor_power (a := 5) (c := 318950) big d (by decide)
  have l := (block_δ big i).le.trans (block_base big i h)
  refine (mul_le_mul k use p (tower_pos _ _).le).trans ?_
  rw [mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) l

theorem path_exact (big : 6000001 ≤ t) (dim : q ≤ t^318730) :
    pathLoss t q (4*t^318840) ≤ (tower t 318810)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^318840) ≤ (tower t 318840)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 318810) big dim (by decide)
  have w : 2 ≤ tower t 318810 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [pathLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 318840; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))

theorem path_invariance [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ blockTrack t i h*tower t 318950)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 318810)⁻¹ := by
  have ep := mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos t 318950).le
  exact (path_move b a prep captures v ord c le_rfl _ X n _ ep
    (path_ready big ep le_rfl) fix).trans (path_exact big (ord.trans (moment_order_le big _)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An approximation to left invariance on all products of boundedly many real matrix coefficients, by a single finitely supported distribution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

def testProd {I : Type} [Fintype I] (z w : I → E) (U : Rot E) :=
  ∏ j, ⟪U (z j),w j⟫

def MomentLaw (law : Law E) (t : ℕ) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) :=
  ∀ V, Admissible Q J K V → ∀ {I : Type} [Fintype I], Fintype.card I ≤ momentOrder t (finrank ℝ E) →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ (tower t 318810)⁻¹

section
variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

theorem testProd_mean (z w : I → E) (law : Law E) (V : Rot E) :
    law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U)) =
      ⟪law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z)),mono b c w⟫ := by
  rw [inner_sub_left,Law.mean_inner]
  have eq : liftRot b c V (law.mean (productAt b c z)) =
      law.mean (fun U => productAt b c z (V*U)) := by
    unfold Law.mean productAt
    simp only [map_sum,map_smul,lift_pure]
    rfl
  rw [eq,Law.mean_inner]
  simp only [productAt,mono_inner,testProd]
  rfl

theorem testProd_displace {z : I → E} (w : I → E) (n : ∀ j, ‖w j‖ ≤ 1) {δ : ℝ}
    (bound : ‖law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z))‖ ≤ δ) :
    |law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U))| ≤ δ := by
  rw [testProd_mean b c]
  refine (inner_estimate _ ?_).trans bound
  rw [mono_norm]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => n i)).trans_eq (by simp)
end

variable [Finite A] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

theorem design_from_comparison (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (test : law.Compares (relatives s U) (blockTrack t i h)
      (blockTrack t i h*tower t 318940) (blockTrack t i h*tower t 318940)) :
    MomentLaw law t Q J K := by
  classical
  intro V v I _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (I → D)
  obtain ⟨Q',r',c',fixed⟩ := stable_cover a
  obtain ⟨b,z,wz⟩ := CutGram.align (forbidden J K Q')
  have prep : Prepared b a := ⟨Q',z,r',wz,c',fixed⟩
  let c : OrthonormalBasis (I → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply path_invariance b a prep captures c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  have p := track_positive big i h
  refine (productAt_fixed b c n hW (mul_nonneg p.le (tower_pos _ _).le) p.le test).trans ?_
  refine design_move big i h (design_small big a.index a.stage) rfl ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact design_precision big a.dim (ord.trans (moment_order_le big _)) i h

theorem short_design (a : Ready big i h s U J K) :
    ∃ (Q : Submodule ℝ E) (law : Law E) (q : ℕ), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      law.Short (relatives s U) q ∧ q ≤ 2^(t^2579963) ∧
      q*blockTrack t i h ≤ (tower t 318925)⁻¹ ∧ MomentLaw law t Q J K ∧
      Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 318975) := by
  obtain ⟨Q,rk,cap,fixed⟩ := stable_cover a
  have p := track_positive big i h
  have ep := mul_pos p (tower_pos t 318940)
  obtain ⟨j,low,high⟩ := integral_step ep (design_small big a.index a.stage)
  have fee := design_length big a.dim i h high
  obtain ⟨ν,short,test⟩ := short_law (a := 0) (l := t^2579963)
    (relatives s U) ep p (track_box big i h) low le_rfl
  rw [pow_zero,inv_one,mul_one] at test
  exact ⟨Q,ν,_,rk,short,fee.2,fee.1,design_from_comparison a cap test,fixed⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Symmetrization by taking independent samples and multiplying one by the inverse of the other. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Law E}
  {S : Finset (Rot E)} {q : ℕ}

def diffMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1,p.1.2*p.2.2⁻¹)

variable [DecidableEq (Rot E)]

def diffs (ν : Law E) := (ν.atoms ×ˢ ν.atoms).image diffMark

def diffMass (ν : Law E) (i : Mark E) :=
  ∑ p ∈ ν.atoms ×ˢ ν.atoms, if diffMark p = i then ν.mass p.1 * ν.mass p.2 else 0

theorem diffs_eval (ν : Law E) (f : Rot E → ℝ) :
    ∑ i ∈ diffs ν, diffMass ν i * f i.2 = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) := by
  unfold diffMass
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ ν.atoms ×ˢ ν.atoms, ν.mass p.1 * ν.mass p.2 * f (diffMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left (show diffMark p ∈ diffs ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product,sum_comm]
      simp only [Law.mean,smul_eq_mul,mul_sum,diffMark]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def symLaw (ν : Law E) : Law E where
  atoms := diffs ν
  mass := diffMass ν
  pos := fun _ _ => sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (ν.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl
  total := by simpa only [mul_one,Law.mean_const] using diffs_eval ν (fun _ => 1)

theorem sym_eval (ν : Law E) (f : Rot E → ℝ) :
    (symLaw ν).mean f = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) :=
  diffs_eval ν f

def Reversible (ν : Law E) := ∀ f : Rot E → ℝ, ν.mean (fun U => f U⁻¹) = ν.mean f

theorem reversible_sym (ν : Law E) : Reversible (symLaw ν) := by
  intro f
  rw [sym_eval,sym_eval]
  simp only [mul_inv_rev,inv_inv,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sym_short (inv : S⁻¹ = S) (short : ν.Short S q) :
    (symLaw ν).Short S (2*q) := by
  intro i hi
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp (show i ∈ diffs ν from hi)
  obtain ⟨a,b⟩ := mem_marks.mp (short (mem_product.mp h).1)
  obtain ⟨c,d⟩ := mem_marks.mp (short (mem_product.mp h).2)
  rw [mem_marks]
  change x.1+y.1 ≤ 2*q ∧ x.2*y.2⁻¹ ∈ S^(x.1+y.1)
  rw [pow_add]
  refine ⟨by rw [two_mul]; exact Nat.add_le_add a c,Finset.mul_mem_mul b ?_⟩
  have w : y.2⁻¹ ∈ (S^y.1)⁻¹ := mem_inv.mpr ⟨y.2,d,rfl⟩
  rwa [← inv_pow,inv] at w

omit [DecidableEq (Rot E)] in
theorem mean_difference (ν : Law E) (f g : Rot E → ℝ) {δ : ℝ}
    (h : ∀ V, |f V-g V| ≤ δ) : |ν.mean f-ν.mean g| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun i => ν.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (ν.pos i hi)]
    exact mul_le_mul_of_nonneg_left (h _) (ν.pos _ hi)
  rw [← sum_mul,ν.total,one_mul]

set_option exponentiation.threshold 25000000

theorem MomentLaw.sym {t : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
    (a : MomentLaw ν t Q J K) : MomentLaw (symLaw ν) t Q J K := by
  intro V v I _ ord z w n m
  rw [sym_eval,sym_eval]
  refine mean_difference _ _ _ fun Y => ?_
  simp only [← mul_assoc]
  exact a V v ord (fun i => (Y⁻¹ : Rot E) (z i)) w
    (fun i => by rw [LinearIsometryEquiv.norm_map]; exact n i) m

theorem relatives_inv {A : Type} (s : Finset A) (U : A → Rot E) :
    (relatives s U)⁻¹ = relatives s U := by
  have good (V) (h : V ∈ relatives s U) : V⁻¹ ∈ relatives s U := by
    obtain ⟨x,hx,y,hy,rfl⟩ := unpack h
    rw [mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  refine Subset.antisymm ?_ ?_
  · intro V h
    obtain ⟨W,hW,rfl⟩ := mem_inv.mp h
    exact good _ hW
  exact fun V h => mem_inv.mpr ⟨V⁻¹,good _ h,inv_inv _⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
