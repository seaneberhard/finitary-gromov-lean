/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotPairSmallCost
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude

/-! Start the covariance induction with unprojected lists and a common recording of the pair eigenspaces. -/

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
variable {X I D E : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {t i h : ℕ} {big : 6000001 ≤ t}
  {L : Type} [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E}

theorem mass_lists (a : Ready big i h s U J K) (b : OrthonormalBasis D ℝ E)
    (ord : Fintype.card I ≤ t^65)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (blockTrack t i h*tower t 20760))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    ∃ u : I → Table (Fin (t^287264)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 300518)⁻¹ * samplingScale (power t 300001) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^287264)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^287264) := ⟨by positivity⟩
  have fit : (Fintype.card I:ℝ)*(2/(Fintype.card (Fin (t^287264)):ℝ)) ≤ 1/2 := by
    rw [Fintype.card_fin]
    refine (sample_fit big ord).trans ?_
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 287199 (by decide)]
  have sz : t^((splitSize t (finrank ℝ E))+(splitSize t (finrank ℝ E))+520) ≤ t^287199*finrank ℝ E := by
    have h := Nat.le_log_of_pow_le (by omega : 1 < t) a.rank
    have pos := (pow_pos tp _).trans_le a.rank
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self t pos.ne'))
    rw [← pow_add]
    refine Nat.pow_le_pow_right tp ?_
    unfold splitSize Rotations.Interval.Pilot.splitAt
    split <;> omega
  have dp : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr ((pow_pos tp _).trans_le a.rank)
  have p := small_debit big a.dim sz ord dp (norm_nonneg _) flat
  have z : ∑ j, purity (splitAt j D) v ≤
      (Fintype.card I:ℝ)*((512*(power t (splitSize t (finrank ℝ E))*‖mat (raw v)‖))^2+2*(power t 114000)⁻¹) := by
    refine (sum_le_sum fun j _ => Ready.pair_mass a norm (fixed j) (harm j)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have f : ∑ A ∈ (univ : Finset I).powersetCard 2, purity (splitSet A D) v ≤ (Fintype.card I:ℝ)^2 := by
    refine (sum_le_sum (fun A _ => (purity_le (splitSet A D) v).trans
      ((pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2)))).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_le_pow _ _
  have q := ordered_variance _ norm z f fit
  let r := (power t 300518)⁻¹ * samplingScale (power t 300001) (finrank ℝ E)
  have ap : 0 < r := mul_pos (inv_pos.mpr (power_pos big _)) (div_pos (power_pos big _) dp)
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by rw [Fintype.card_fin]; change _ ≤ (power t 300518)⁻¹ * _ / 2; exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr p)) (pad_bound _ norm fit)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use more orientations in larger dimension and charge their accumulated errors at the actual dimension. -/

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
variable {t d : ℕ}

def turns (t d : ℕ) := min 110 ((Nat.log t d-287319)/1014+2)
def turnRank (t d : ℕ) := 507*turns t d - 8
def turnError (t d : ℕ) := 507*turns t d + 1

theorem turns_bound (t d : ℕ) : 2 ≤ turns t d ∧ turns t d ≤ 110 := by
  unfold turns
  omega

theorem turns_target (t d : ℕ) : turnRank t d+8 ≤ 507*turns t d := by
  have := turns_bound t d
  unfold turnRank
  omega

theorem turns_fee (big : 6000001 ≤ t) (rank : t^287396 ≤ d) :
    8*power t ((splitSize t d) + turnError t d) ≤ (d:ℝ) := by
  have n := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have u : (splitSize t d) + turnError t d < Nat.log t d := by
    unfold turnError turns splitSize Rotations.Interval.Pilot.splitAt
    split <;> omega
  have v : 0 < d := (pow_pos (by omega : 0 < t) 287396).trans_le rank
  exact (power_gain big u (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

theorem turns_fit (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    d ≤ t^(287319+(turnRank t d+turnRank t d)) := by
  have v : 1 < t := by omega
  have n := (Nat.log_mono_right dim).trans_eq (Nat.log_pow v _)
  refine (Nat.lt_pow_succ_log_self v d).le.trans (Nat.pow_le_pow_right (by omega) ?_)
  unfold turnRank turns
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A small change in each signed row has an exact expansion in the padded product of lists. The original tests form a subfamily. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq D] [DecidableEq M]

def rowLift (h : I → M → D → ℝ) (i : I) (m : M) : M ⊕ D → ℝ :=
  Sum.elim (diag m) (h i m)

def rowCoeff (h : I → M → D → ℝ) (y : I → M) (z : I → M ⊕ D) :=
  ∏ i, rowLift h i (y i) (z i)

theorem rowLift_eval (v : (I → D) → E) (u : I → Table M D)
    (h : I → M → D → ℝ) (y : I → M) :
    ∑ z, rowCoeff h y z • rowEval v (paddedRow u) z =
      rowEval v (basicRow u+h) y := by
  simp only [rowCoeff,rowEval,mix,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => rowLift h i (y i) z * paddedRow u i z (x i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp [rowLift,paddedRow,diag,ite_mul,mul_ite]

omit [DecidableEq D] [DecidableEq M] [Fintype M] in
theorem lifted_test (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (u : I → Table M D) (V : Rot E) (y : I → M) :
    rowEval v (basicRow u + fun i m x =>
      ⟪V (signedRow b (u i) m)-signedRow b (u i) m,b x⟫) y =
      test b v (fun i => V (signedRow b (u i) (y i))) := by
  simp only [rowEval,basicRow,mix,test,Pi.add_apply,inner_sub_left,row_inner,add_sub_cancel]

omit [DecidableEq M] in
theorem basic_energy (u : I → Table M D) (v : (I → D) → E) :
    ∑ y, ‖rowEval v (basicRow u) y‖^2 ≤ padEnergy u v := by
  classical
  let j : (I → M) → (I → M ⊕ D) := fun y i => .inl (y i)
  have inj : Function.Injective j := by
    intro y z e
    exact funext fun i => Sum.inl.inj (congrFun e i)
  have h : ∑ z ∈ univ.image j, ‖rowEval v (paddedRow u) z‖^2 ≤ padEnergy u v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_image inj.injOn] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Small entrywise errors stay small under products of the padded list maps, in both row and column sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq M] {h : I → M → D → ℝ}

omit [DecidableEq I] [Fintype D] [Fintype M] in
theorem rowCoeff_sub (h : I → M → D → ℝ) (y : I → M) (z : I → M ⊕ D) :
    |rowCoeff h y z-rowCoeff 0 y z| =
      ∏ i, |rowLift h i (y i) (z i)| - ∏ i, |rowLift (0 : I → M → D → ℝ) i (y i) (z i)| := by
  simp only [rowCoeff,← abs_prod]
  by_cases u : ∃ i d, z i = Sum.inr d
  · obtain ⟨i,d,r⟩ := u
    rw [prod_eq_zero (f := fun j => rowLift (0 : I → M → D → ℝ) j (y j) (z j))
      (mem_univ i) (by simp [r,rowLift]),sub_zero,abs_zero,sub_zero]
  have e (i : I) : rowLift h i (y i) (z i) = rowLift (0 : I → M → D → ℝ) i (y i) (z i) := by
    cases a : z i with
    | inl m => rfl
    | inr d => exact (u ⟨i,d,a⟩).elim
  simp only [e,sub_self,abs_zero]

theorem kernel_product {X : Type} [Fintype X] (f g : I → X → ℝ)
    (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2)
    (small : ∀ i, ∑ x, |g i x| ≤ 1)
    (near : ∀ i, |(∑ x, |f i x|) - (∑ x, |g i x|)| ≤ ε) :
    ∑ z : I → X, ((∏ i, |f i (z i)|) - ∏ i, |g i (z i)|) ≤
      2 * Fintype.card I * ε := by
  have q : 0 ≤ 1+ε := by linarith
  have a (i : I) : |(∑ x, |f i x|)| ≤ 1+ε := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    linarith only [small i,(abs_le.mp (near i)).2]
  have b (i : I) : |(∑ x, |g i x|)| ≤ 1+ε := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    linarith only [small i,p]
  have c := product_change univ (fun i => ∑ x, |f i x|) (fun i => ∑ x, |g i x|) p q a b
    (fun i => (near i).trans (le_mul_of_one_le_left p (by linarith)))
  rw [card_univ] at c
  have l : (1+ε) ^ Fintype.card I ≤ 2 := (short_power _ p fit).trans (by linarith)
  rw [sum_sub_distrib,← Fintype.prod_sum (fun i x => |f i x|),← Fintype.prod_sum (fun i x => |g i x|)]
  exact (le_trans (le_abs_self _) c).trans
    ((mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by ring))

theorem kernel_row (step : ∀ i m x, |h i m x| ≤ δ)
    (e : Fintype.card D * δ ≤ ε) (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) (y : I → M) :
    ∑ z, |rowCoeff h y z-rowCoeff 0 y z| ≤ 2*Fintype.card I*ε := by
  simp only [rowCoeff_sub]
  apply kernel_product (fun i z => rowLift h i (y i) z)
    (fun i z => rowLift (0 : I → M → D → ℝ) i (y i) z) p fit
  · intro i
    rw [Fintype.sum_sum_type]
    simp [rowLift,diag,apply_ite abs]
  · intro i
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [rowLift,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,abs_zero,sum_const_zero,
      add_zero,add_sub_cancel_left]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact (sum_le_card_nsmul _ _ _ (fun x _ => step i (y i) x)).trans (by
      simpa only [card_univ,nsmul_eq_mul] using e)

omit [Fintype D] in
theorem kernel_column (step : ∀ i m x, |h i m x| ≤ δ)
    (e : Fintype.card M * δ ≤ ε) (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) (z : I → M ⊕ D) :
    ∑ y, |rowCoeff h y z-rowCoeff 0 y z| ≤ 2*Fintype.card I*ε := by
  simp only [rowCoeff_sub]
  apply kernel_product (fun i y => rowLift h i y (z i))
    (fun i y => rowLift (0 : I → M → D → ℝ) i y (z i)) p fit
  · intro i
    cases z i <;> simp [rowLift,diag,apply_ite abs]
  · intro i
    cases z i with
    | inl m => simpa only [rowLift,Sum.elim_inl,sub_self,abs_zero] using p
    | inr d =>
      simp only [rowLift,Sum.elim_inr,Pi.zero_apply,abs_zero,sum_const_zero,sub_zero]
      rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
      exact (sum_le_card_nsmul _ _ _ (fun m _ => step i m d)).trans (by
        simpa only [card_univ,nsmul_eq_mul] using e)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the aggregate change of the tests, weighted by their own norms. A Schur estimate uses the energy of the enlarged list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

theorem weighted_action {A B : Type} [Fintype A] [Fintype B]
    (k : A → B → ℝ) (X : A → E) (Y : B → E) {r : ℝ}
    (row : ∀ i, ∑ j, |k i j| ≤ r) (col : ∀ j, ∑ i, |k i j| ≤ r) :
    ∑ i, ‖∑ j, k i j • Y j‖ * ‖X i‖ ≤ r*((∑ i, ‖X i‖^2) + ∑ j, ‖Y j‖^2) := by
  let a (i : A) (j : B) := |k i j| * ‖X i‖^2
  let b (i : A) (j : B) := |k i j| * ‖Y j‖^2
  calc
    _ ≤ ∑ i, ∑ j, (a i j + b i j) := by
      refine sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg (X i))).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      unfold a b
      rw [norm_smul,Real.norm_eq_abs,mul_assoc,← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith only [sq_nonneg (‖Y j‖-‖X i‖),sq_nonneg ‖X i‖,sq_nonneg ‖Y j‖]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := b),mul_add,mul_sum,mul_sum]
      apply add_le_add
      · exact sum_le_sum fun i _ => by
          unfold a
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
      · exact sum_le_sum fun j _ => by
          unfold b
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

variable [DecidableEq D] [DecidableEq M] {h : I → M → D → ℝ}
  {v : (I → D) → E} {u : I → Table M D}

theorem padded_change (step : ∀ i m x, |h i m x| ≤ δ)
    (d : Fintype.card D * δ ≤ ε) (m : Fintype.card M * δ ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    ∑ y, ‖rowEval v (basicRow u+h) y-rowEval v (basicRow u) y‖ * ‖rowEval v (basicRow u) y‖ ≤
      (16*Fintype.card I*ε)*Fintype.card (I → M) := by
  let k := fun y z => rowCoeff h y z-rowCoeff 0 y z
  have c (y : I → M) : rowEval v (basicRow u+h) y-rowEval v (basicRow u) y =
      ∑ z, k y z • rowEval v (paddedRow u) z := by
    simp only [k,sub_smul,sum_sub_distrib,rowLift_eval,add_zero]
  simp_rw [c]
  refine (weighted_action k _ _ (kernel_row step d p fit) (kernel_column step m p fit)).trans ?_
  have b := (basic_energy u v).trans e
  refine (mul_le_mul_of_nonneg_left (add_le_add b e) (by positivity)).trans_eq ?_
  ring

omit [DecidableEq D] [DecidableEq M] [Fintype M] in
theorem signed_shift [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (U : Rot E) (w : Table M D) (m : M)
    (a : ‖U (probe b w m)-probe b w m‖ ≤ δ) (x : D) :
    |⟪U (signedRow b w m)-signedRow b w m,b x⟫| ≤ Fintype.card D * δ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one,mul_one]
  rw [probe,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at a
  exact (inv_mul_le_iff₀ (by positivity)).mp a

theorem signed_change [Nonempty D] (b : OrthonormalBasis D ℝ E)
    {κ : ℝ} (fix : ∀ i m, ‖V (probe b (u i) m)-probe b (u i) m‖ ≤ κ)
    (d : Fintype.card D*(Fintype.card D * κ) ≤ ε)
    (m : Fintype.card M*(Fintype.card D * κ) ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    let Y := rowEval v (basicRow u)
    ∑ y, ‖test b v (fun i => V (signedRow b (u i) (y i))) - Y y‖ * ‖Y y‖ ≤
      (16*Fintype.card I*ε)*Fintype.card (I → M) := by
  have c := padded_change (fun i m => signed_shift b V (u i) m (fix i m)) d m p fit e
  simp only [lifted_test] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A padded list with bounded average energy gives a uniform motion estimate from a fixed precision on the probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [FiniteDimensional ℝ E]
  {u : I → Table M D} {v : (I → D) → E}

theorem raw_action {A : Type} [Fintype A] (V : Rot E) (Y : A → E) :
    ‖op V * mat (raw Y)-mat (raw Y)‖ ≤ ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ := by
  let L : E ⊗[ℝ] E := ∑ y, (V (Y y)-Y y) ⊗ₜ[ℝ] Y y
  have e : op V * mat (raw Y) - mat (raw Y) = mat L := by
    simp only [raw,L,map_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ext z
    change V (mat (Y x ⊗ₜ[ℝ] Y x) z) - mat (Y x ⊗ₜ[ℝ] Y x) z =
      mat ((V (Y x)-Y x) ⊗ₜ[ℝ] Y x) z
    simp only [mat_pure,InnerProductSpace.rankOne_apply,map_smul,smul_sub]
  rw [e]
  refine (mat_op _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_tmul,le_refl]

theorem sampled_action [Nonempty M] (v : (I → D) → E) (u : I → Table M D) (V : Rot E) :
    let Y := rowEval v (basicRow u)
    Fintype.card (I → M)*‖op V * mat (sampled u v)-mat (sampled u v)‖ ≤
      ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ := by
  have a := raw_action V (rowEval v (basicRow u))
  rw [basic_covariance,map_smul,mul_smul_comm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)] at a
  exact a

omit [FiniteDimensional ℝ E] in
theorem weighted_change {A : Type} [Fintype A] (V : Rot E) (Y Z : A → E)
    {κ c : ℝ} (p : 0 ≤ κ) (a : ∀ y, ‖V (Y y)-Z y‖ ≤ κ)
    (m : ∑ y, ‖Z y-Y y‖ * ‖Y y‖ ≤ c*Fintype.card A)
    (e : ∑ y, ‖Y y‖^2 ≤ 4*Fintype.card A) :
    ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ ≤ (5*κ+c)*Fintype.card A := by
  have h (y : A) (_ : y ∈ univ) :
      ‖V (Y y)-Y y‖ * ‖Y y‖ ≤ κ*(1+‖Y y‖^2)+‖Z y-Y y‖ * ‖Y y‖ := by
    refine (mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (Z y) _).trans
      (add_le_add (a y) le_rfl)) (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (1-‖Y y‖),sq_nonneg ‖Y y‖]) p) le_rfl
  have b := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  linarith only [b,m,mul_le_mul_of_nonneg_left e p]

variable [Nonempty M] [Nonempty D] [DecidableEq D] [DecidableEq M]

theorem padded_motion (b : OrthonormalBasis D ℝ E) (dp : 0 ≤ δ)
    (test : TracksTest b v V δ) {κ : ℝ}
    (fix : ∀ i m, ‖V (probe b (u i) m)-probe b (u i) m‖ ≤ κ)
    (d : Fintype.card D*(Fintype.card D * κ) ≤ ε)
    (m : Fintype.card M*(Fintype.card D * κ) ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    ‖op V * mat (sampled u v)-mat (sampled u v)‖ ≤
      5*(δ*(Fintype.card D:ℝ)^Fintype.card I)+16*Fintype.card I*ε := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (I → M):ℝ) by positivity)
  rw [mul_comm (Fintype.card (I → M):ℝ) (_+_)]
  refine (sampled_action v u V).trans
    (weighted_change _ _ _ (by positivity) ?_ (signed_change b fix d m p fit e)
      ((basic_energy u v).trans e))
  intro y
  rw [basicRow_test v b]
  exact test _ (fun i => row_norm _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A fixed recording exponent pays for all errors from the sign probes. Only the equivariance error of the original tensor still depends on the number of slots. -/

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

variable {t d j m a b : ℕ}

theorem pad_cost (big : 6000001 ≤ t) (small : m ≤ t^300001) (dim : d ≤ t^300001) :
    (m:ℝ)*(d*(tower t 9)⁻¹) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
    one_mul]
  have x := projected_dim big small 6 (by decide)
  have y := projected_dim big dim 6 (by decide)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul x y (by positivity) (tower_pos _ _).le)
    (tower_pos t 6).le).trans ?_
  rw [← sq,← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem pad_fit (big : 6000001 ≤ t) (ord : j ≤ t^300001) :
    (j:ℝ)*(tower t 6)⁻¹ ≤ 1/2 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  refine (mul_le_mul (projected_dim big ord 4 (by decide))
    (le_trans (by norm_num : (2:ℝ) ≤ 80000) (tower_big big 4 (by decide)))
    (by norm_num) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

theorem pad_test (big : 6000001 ≤ t) (lower : 6 ≤ a) (upper : a < b)
    {x y : ℝ} (eqv : x ≤ (tower t b)⁻¹) (p : 0 ≤ y) (size : y ≤ tower t a) :
    x*y ≤ (tower t 6)⁻¹ := by
  refine (mul_le_mul eqv size p (inv_nonneg.mpr (tower_pos _ _).le)).trans ?_
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_left (tower_mono big lower) (tower_pos t a).le).trans ?_
  rw [← sq]
  exact tower_raise big upper (by omega)

theorem pad_total (big : 6000001 ≤ t) (ord : j ≤ t^300001)
    {x : ℝ} (test : x ≤ (tower t 6)⁻¹) :
    5*x+16*j*(tower t 6)⁻¹ ≤ (tower t 4)⁻¹ := by
  let w := tower t 4
  have k := projected_dim big ord 4 (by decide)
  have h : 80000 ≤ w := tower_big big 4 (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_left test (by norm_num : (0:ℝ) ≤ 5)) le_rfl).trans ?_
  rw [← add_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have v : 5+16*(j:ℝ) ≤ w^2 := by
    change (j:ℝ) ≤ w at k
    nlinarith only [k,h,sq_nonneg (w-20)]
  refine (mul_le_mul_of_nonneg_right v (tower_pos _ _).le).trans ?_
  change w^2*w ≤ _
  rw [← pow_succ]
  exact tower_raise big (by decide : 4 < 6) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Retain a large cell of the adjusted rotations on which the chosen sampled covariance is nearly fixed on the left. -/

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

omit [DecidableEq I] in
theorem freeze [Nonempty D] (ne : s.Nonempty) (U : L → Rot E)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (l : ℕ) (ρ : ℝ) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*(Fintype.card (I × M)*finrank ℝ E))*price r U ρ ∧
      ∀ a ∈ r, ∀ c ∈ r, ∀ i j, ‖((U a)⁻¹*U c) (probe b (u i) j)-probe b (u i) j‖ ≤
        ((2:ℝ)^l)⁻¹ := by
  let f := Fintype.equivFin (I × M)
  let v := fun p : I × M => probe b (u p.1) p.2
  obtain ⟨r,sub,good,keep,k⟩ := fix_tuple ne U (fun x => v (f.symm x))
    (fun x => probe_norm _ _ _) l ρ
  refine ⟨r,sub,good,keep,fun a ha c hc i j => ?_⟩
  have e := k c hc a ha (f (i,j))
  rw [f.symm_apply_apply] at e
  rw [← (U a).norm_map,map_sub]
  change ‖U a ((U a).symm (U c (v (i,j))))-U a (v (i,j))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem probe_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^20530)
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 20760))
    (u : I → Table (Fin (t^67570)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^67570))) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^287368)*price r U ((weak big).ρ 0) ∧
      ∀ x ∈ r, ∀ y ∈ r,
        ‖(op (U x) - op (U y))*mat (sampled u v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^67570) := ⟨by positivity⟩
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨r,sub,n,keep,fix⟩ := freeze ne U b u (t^9) ((weak big).ρ 0)
  refine ⟨r,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact probe_cost big ord
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨sub hy,sub hx⟩,rfl⟩
  have d : Fintype.card D ≤ t^300001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^300001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^67570)) ≤ t^300001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp (by decide)
  have p := padded_motion b (mul_nonneg ((block_δ big i).le.trans (block_base big i h))
    (tower_pos _ _).le) (test _ m) (fix y hy x hx) (pad_cost big d d) (pad_cost big sz d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 20540) (by decide)
    (test_small big a.index a.stage) (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Trace normalization makes the identity the closest real scalar in Hilbert–Schmidt norm. A small exceptional row space therefore suffices for a global square estimate. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {a δ : ℝ}

theorem vec_id_sq : ‖vec (1 : E →L[ℝ] E)‖^2 = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b]
  simp [b.orthonormal.norm_eq_one]

theorem trace_min (tr : ⟪vec (1 : E →L[ℝ] E),vec D⟫ = finrank ℝ E) (a : ℝ) :
    ‖vec (1-D)‖^2 ≤ ‖vec (D-a • 1)‖^2 := by
  rw [vec_sub,vec_sub,vec_smul,norm_sub_sq_real,norm_sub_sq_real]
  erw [real_inner_smul_right (vec D) (vec (1 : E →L[ℝ] E)) a,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,vec_id_sq,real_inner_comm _ (vec D),tr]
  nlinarith only [mul_nonneg (sq_nonneg (a-1))
    (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))]

theorem norm_pair_sq {F : Type} [NormedAddCommGroup F] (x y : F) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

theorem project_sq (P : Submodule ℝ E) (Y : E →L[ℝ] E) :
    ‖vec Y‖^2 ≤ 2*finrank ℝ P*‖Y‖^2 + 2*finrank ℝ E*‖Pᗮ.starProjection*Y‖^2 := by
  have split : P.starProjection*Y + Pᗮ.starProjection*Y = Y := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul]
    abel
  have f := pow_le_pow_left₀ (norm_nonneg _) (rows_bound P Y) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at f
  conv => lhs; rw [← split,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  linarith only [f,vec_bound (Pᗮ.starProjection*Y)]

theorem normalized_close (P : Submodule ℝ E)
    (tr : ⟪vec (1 : E →L[ℝ] E),vec D⟫ = finrank ℝ E)
    (fit : ‖D-a • 1‖ ≤ 20)
    (small : ‖Pᗮ.starProjection*(D-a • 1)‖ ≤ δ) :
    ‖vec (1-D)‖^2 ≤ 800*finrank ℝ P + 2*finrank ℝ E*δ^2 := by
  refine (trace_min tr a).trans ((project_sq P _).trans (add_le_add ?_ ?_))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) fit 2)
      (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniformity in the adjusted block forces a flat first marginal to be close to the normalized identity, including all exceptional rows. -/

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

variable {E L : Type} [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}
  {J K D : E →L[ℝ] E}

theorem scalar_cut (a : Ready big i h s U J K)
    (symm : D.toLinearMap.IsSymmetric)
    (fixed : Fixed (relatives s U) id D (blockTrack t i h*tower t 20760)) :
    ∃ (θ : ℝ) (P : Submodule ℝ E), |θ| ≤ ‖D‖ ∧ finrank ℝ P < 2*t^(splitSize t (finrank ℝ E)) ∧
      ‖Pᗮ.starProjection * (D-θ • 1)‖ ≤ (tower t 4)⁻¹ := by
  let p := blockStages (splitSize t (finrank ℝ E)) big a.dim a.index
  obtain ⟨x,hx,hard,_⟩ := a.cells.uniform
  have q : t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by have := pair_rank big a.rank; omega
  have f : (finrank ℝ E : ℝ)^2*(p.g⁻¹*(2*p.test h)) ≤
      (outer big).τ i-4*blockTrack t i h :=
    le_sub_iff_add_le.mpr (p.fit h a.stage _ le_rfl)
  have tiny : blockTrack t i h * tower t 20760 ≤ 2*p.test h := by
    refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 20760 ≤ 20835))
      ((block_δ big i).le.trans (block_base big i h))).trans ?_
    exact le_mul_of_one_le_left (p.ep _ a.stage) (by norm_num)
  have g (y) (hy : y ∈ s) : ‖D*op ((U x)⁻¹*U y)-op ((U x)⁻¹*U y)*D‖ ≤ 2*p.test h :=
    (fixed _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)).trans tiny
  obtain ⟨θ,P,u,r,_,m⟩ := hard.median p.rp q symm g p.gp f
  exact ⟨θ,P,u,r,m.trans (p.gap _ le_rfl)⟩

omit [DecidableEq (Rot E)] in
theorem scale_close {d θ : ℝ} (dp : 0 ≤ d) (P : Submodule ℝ E)
    (tr : ⟪vec (1 : E →L[ℝ] E),vec (d • D)⟫ = finrank ℝ E)
    (flat : d*‖D‖ ≤ 10) (scalar : |θ| ≤ ‖D‖)
    (small : ‖Pᗮ.starProjection*(D-θ • 1)‖ ≤ (tower t 4)⁻¹) :
    ‖vec (1-d • D)‖^2 ≤ 800*finrank ℝ P + 2*finrank ℝ E*(d*(tower t 4)⁻¹)^2 := by
  apply normalized_close (a := d*θ) P tr
  · rw [← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg dp]
    have u : ‖θ • (1:E →L[ℝ] E)‖ ≤ ‖D‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (opNorm_le_bound _ zero_le_one
        fun x => by simp)).trans scalar
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) dp).trans ?_
    linarith only [flat,mul_le_mul_of_nonneg_left u dp]
  rw [← smul_smul,← smul_sub,mul_smul_comm,norm_smul,Real.norm_of_nonneg dp]
  exact mul_le_mul_of_nonneg_left small dp

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Error budgets for the population covariance and for its approximation by the signed lists. -/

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

variable {t d r : ℕ}

theorem trace_cost (big : 6000001 ≤ t) (dim : d ≤ t^300001) (rank : r < 2*t^(splitSize t d)) :
    (800:ℝ)*r + 2*d*((d:ℝ)*(tower t 4)⁻¹)^2 ≤ power t ((splitSize t d)+50) := by
  have q : (d:ℝ)^3 ≤ tower t 4 := by
    have p := Nat.pow_le_pow_left dim 3
    rw [← pow_mul] at p
    exact (show (d:ℝ)^3 ≤ power t (300001*3) by
      unfold power; exact_mod_cast p).trans (polynomial_le_tower big (by decide) _ (by decide))
  have g := tower_pos t 4
  have b : (d:ℝ)*((d:ℝ)*(tower t 4)⁻¹)^2 ≤ 1 := by
    rw [mul_pow,← mul_assoc,← pow_succ',inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact q.trans (le_self_pow₀ (tower_one _ _) (by decide))
  have a : (r:ℝ) ≤ 2*power t (splitSize t d) := by unfold power; exact_mod_cast rank.le
  linarith only [a,b,power_one big (splitSize t d),
    power_gain big (by omega : (splitSize t d) < ((splitSize t d)+50)) (by norm_num : (1602:ℝ) ≤ 6000001)]

theorem sample_scale (big : 6000001 ≤ t) (x : ℝ) :
    (x * power t 300001 * (power t 300518)⁻¹) * power t 517 = x := by
  rw [mul_assoc x,← div_eq_mul_inv, mul_assoc,div_mul_eq_mul_div,power_mul,
    div_self (power_pos big 300518).ne',mul_one]

theorem combined_scale (big : 6000001 ≤ t) {x y : ℝ} {u : ℕ}
    (rank : power t (u+570) ≤ x) (fit : y*power t 517 ≤ x) :
    (2*power t (u+50) + 2*y)*power t 516 ≤ x := by
  have a := (power_gain big (by omega : (u+50)+516 < (u+570))
    (by norm_num : (4:ℝ) ≤ 6000001)).trans rank
  rw [← power_mul] at a
  have b := power_gain big (by decide : 516 < 517)
    (by norm_num : (4:ℝ) ≤ 6000001)
  by_cases h : 0 ≤ y
  · linarith only [a,fit,mul_le_mul_of_nonneg_left b h]
  linarith only [a,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (power_pos big 516).le,
    (power_pos big _).le.trans rank]

open ContinuousLinearMap TensorProduct
variable {X L E : Type} [Finite L] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E} {i h : ℕ} {big : 6000001 ≤ t}
  {v : X → E} {Y : E ⊗[ℝ] E}

def defect (Y : E ⊗[ℝ] E) : E →L[ℝ] E := 1-(finrank ℝ E : ℝ) • mat Y

theorem defect_fit (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 20760)) :
    ‖vec (defect (raw v))‖^2 ≤ power t ((splitSize t (finrank ℝ E))+50) := by
  obtain ⟨θ,P,u,r,m⟩ := scalar_cut a (raw_symm v) (fixed.comm norm.le)
  refine (scale_close (Nat.cast_nonneg _) P ?_ flat u m).trans (trace_cost big a.dim r)
  rw [vec_smul,vec_mat]
  erw [real_inner_smul_right _ (raw v),raw_trace,norm,mul_one]

theorem sampled_fit (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 20760))
    (near : ‖Y-raw v‖^2 ≤
      (power t 300518)⁻¹ * samplingScale (power t 300001) (finrank ℝ E)) :
    ‖vec (defect Y)‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) := by
  let d : ℝ := finrank ℝ E
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have e : vec (defect Y) = vec (defect (raw v)) + d • (raw v-Y) := by
    simp only [defect,vec_sub,vec_smul,vec_mat,d,smul_sub]
    abel
  have h : power t ((splitSize t (finrank ℝ E))+570) ≤ (finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (split_power big a.rank (by omega))
  have b : ‖d • (raw v-Y)‖^2 * power t 517 ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg dp,mul_pow,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (scale_cancel ((power_pos big _).trans_le h) near)
      (power_pos big _).le).trans_eq (sample_scale big d)
  rw [e]
  exact (mul_le_mul_of_nonneg_right ((norm_pair_sq _ _).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (defect_fit a norm flat fixed) (by norm_num : (0:ℝ) ≤ 2)) _))
    (power_pos big _).le).trans (combined_scale big h b)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
