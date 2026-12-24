/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.Spectrum
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctPartialOverlap
public import PowerGap.SuccinctRowContraction
public import PowerGap.SuccinctSlotTest
public import PowerGap.SuccinctTwiceInserts
public import PowerGap.SuccinctWalshTags

/-! Orthogonal sign columns indexed by binary characters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

def walsh (f x : L → Bool) : ℝ := ∏ i, if f i then signAt x i else 1

omit [DecidableEq L] in
theorem walsh_abs (f x : L → Bool) : |walsh f x| = 1 := by
  unfold walsh
  rw [abs_prod]
  apply prod_eq_one
  intro i _
  simp only [signAt]
  split_ifs <;> norm_num

theorem walsh_mean (f g : L → Bool) :
    (univ.expect fun x : L → Bool => walsh f x * walsh g x) = diag f g := by
  by_cases h : f = g
  · subst g
    have m (x) : walsh f x * walsh f x = 1 := by
      rw [← sq,← sq_abs,walsh_abs,one_pow]
    simp [m]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let z := fun (j : L) (b : Bool) =>
    (if f j then (if b then (1:ℝ) else -1) else 1) *
    (if g j then (if b then (1:ℝ) else -1) else 1)
  have zi : univ.expect (z i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases u : f i <;> cases w : g i <;> simp [u,w] at hi ⊢
  rw [diag,ite_eq_right h]
  simp only [walsh,← prod_mul_distrib]
  exact (mean_prod z).trans (prod_eq_zero (mem_univ i) zi)

omit [DecidableEq L] in
theorem walsh_bit (f x : L → Bool) (v : Bool) :
    (if decide (0 < (if v then (1:ℝ) else -1) * walsh f x) then (1:ℝ) else -1) =
      (if v then (1:ℝ) else -1) * walsh f x := by
  have w := walsh_abs f x
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp w with h|h <;> cases v <;> norm_num [h]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The repeated list has a deterministic block and the original random Gram matrix on the remaining coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool}

def tagged (f : D → L → Bool) (u : Table M D) : Table (M × (L → Bool)) D :=
  fun j => decide (0 < signAt u (j.1.1,j.2) * walsh (f j.2) j.1.2)

omit [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq L] in
theorem tagged_sign (f : D → L → Bool) (u : Table M D) (m : M) (w : L → Bool) (a : D) :
    signAt (tagged f u) ((m,w),a) = signAt u (m,a) * walsh (f a) w :=
  walsh_bit (f a) w (u (m,a))

omit [Fintype D] [DecidableEq D] in
theorem tagged_entry (f : D → L → Bool) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = gram u a b * diag (f a) (f b) := by
  rw [← walsh_mean,Fintype.expect_eq_sum_div_card]
  unfold gram
  rw [Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul_sum,Fintype.sum_prod_type]
  simp only [tagged_sign,mul_mul_mul_comm (signAt u (_,a)) (walsh _ _)]

omit [Fintype D] in
theorem tagged_gram [Nonempty M] (h : GoodTag q f) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = if a ∈ q ∧ b ∈ q then gram u a b else diag a b := by
  rw [tagged_entry]
  by_cases e : a=b
  · subst b; simp
  by_cases z : a ∈ q ∧ b ∈ q <;> simp [diag,h a b,z,e]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Covariance of the repeated lists vanishes whenever an exceptional coordinate is selected. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

abbrev taggedRows (f : D → L → Bool) (u : I → Table M D) := fun i => tagged f (u i)

def gate (q : Finset D) (a : D) : ℝ := if a ∈ q then 1 else 0

def walshMask (q : Finset D) (s : Finset I) (x : I → D) := ∏ i ∈ s, gate q (x i)

theorem mean_tagged (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) x y) = diag x y := by
  simp only [tagged_gram h]
  by_cases r : x ∈ q ∧ y ∈ q <;> simp [r,mean_gram]

theorem mean_tagged_weight (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (p : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) p) = diag p.1 p.2 := by
  unfold weight taggedRows
  rw [mean_prod (fun i v => gram (tagged f v) (p.1 i) (p.2 i))]
  simp only [mean_tagged M h,diag_prod]

theorem tagged_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b c d : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) a b * gram (tagged f u) c d) =
      gate q a * gate q b * (gate q c * gate q d) * cov M a b c d + diag a b * diag c d := by
  have k (x y : D) (z : ¬(x ∈ q ∧ y ∈ q)) : gate q x * gate q y = 0 := by
    unfold gate; split_ifs <;> simp_all
  by_cases s : a ∈ q ∧ b ∈ q
  · by_cases t : c ∈ q ∧ d ∈ q
    · simp [gate,s.1,s.2,t.1,t.2,tagged_gram h,cov]
    have p (u : Table M D) : gram (tagged f u) c d = diag c d := by rw [tagged_gram h,ite_eq_right t]
    simp only [k _ _ t,p,← expect_mul,mean_tagged M h,mul_zero,zero_mul,zero_add]
  have p (u : Table M D) : gram (tagged f u) a b = diag a b := by rw [tagged_gram h,ite_eq_right s]
  simp only [k _ _ s,p,← mul_expect,mean_tagged M h,zero_mul,zero_add]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The only purity terms required are those projected on both sides in every selected slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def screenedPiece (q : Finset D) (M : Type) [Fintype M] [DecidableEq M] (s : Finset I)
    (a b : (I → D) × (I → D)) :=
  (walshMask q s a.1 * walshMask q s a.2 * (walshMask q s b.1 * walshMask q s b.2)) * piece M s a b

theorem screened_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) a * weight (taggedRows f u) b)
      - diag a.1 a.2 * diag b.1 b.2 =
        ∑ s ∈ univ.powerset.erase ∅, screenedPiece q M s a b := by
  simp only [weight,taggedRows,← prod_mul_distrib]
  rw [mean_prod (fun i (v : Table M D) =>
    gram (tagged f v) (a.1 i) (a.2 i) * gram (tagged f v) (b.1 i) (b.2 i))]
  simp only [tagged_cov M h]
  rw [prod_add, sum_erase_eq_sub (by simp)]
  simp only [screenedPiece,walshMask,piece,prod_mul_distrib,prod_empty,one_mul,mul_assoc,
    sdiff_empty,diag_prod]

def screened (q : Finset D) (s : Finset I) (v : (I → D) → E) (x : I → D) :=
  walshMask q s x • v x

theorem screened_quad (M : Type) [Fintype M] [DecidableEq M]
    (q : Finset D) (s : Finset I) (v : (I → D) → E) :
    quad (screenedPiece q M s) (pairs v) = quad (piece M s) (pairs (screened q s v)) := by
  simp only [quad,screenedPiece,pairs,screened,TensorProduct.inner_tmul,
    real_inner_smul_left,real_inner_smul_right]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem screened_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => ‖sampled (taggedRows f u) v - raw v‖^2) ≤
      ∑ s ∈ univ.powerset.erase ∅, (2 / (Fintype.card M:ℝ))^s.card *
        purity (splitSet s D) (screened q s v) := by
  simp only [sampled,raw_mix]
  rw [mix_variance (fun u : I → Table M D => weight (taggedRows f u)) _ _
    (mean_tagged_weight M h)]
  simp_rw [screened_cov M h]
  rw [quad_sum _ (screenedPiece q M)]
  exact sum_le_sum fun s _ => (screened_quad _ _ _ _).trans_le (second_piece M _ _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Projected reduced purities in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

abbrev Vacant (s : Finset I) := {i // i ∉ s}

def layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (y : Vacant s → D) : ℝ :=
  T ((splitSet s D).symm (x,y))

def mask (q : Finset D) (x : A → D) := ∏ i, gate q (x i)

def table (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (x : s → D) (y : Vacant s → D) := mask q x * layout s T x y

def pureCut (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) := mass (table q s T)

omit [Fintype D] in
theorem mask_abs (q : Finset D) (x : A → D) : |mask q x| ≤ 1 := by
  unfold mask
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    unfold gate; split <;> norm_num)

omit [DecidableEq D] in
theorem area_layout (s : Finset I) (T : (I → D) → ℝ) :
    area (layout s T) = energy T := by
  rw [← gram_area]
  exact energy_equiv (splitSet s D).symm _ _ fun _ => rfl

theorem table_area (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    area (table q s T) ≤ energy T :=
  (scale_area (layout s T) (mask q) (mask_abs q)).trans_eq (area_layout _ _)

theorem cut_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T ≤ (energy T)^2 :=
  (mass_le (table q s T)).trans (pow_le_pow_left₀ (ap _) (table_area q s T) _)

theorem cut_small (q : Finset D) (s : Finset I) (h : energy T ≤ 1) :
    pureCut q s T ≤ 1 :=
  (cut_energy q s T).trans ((pow_le_pow_left₀ (ep _) h 2).trans_eq (one_pow 2))

theorem cut_nonneg (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    0 ≤ pureCut q s T := mp _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A basis in which the exceptional projection is a coordinate restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

def Aligned (b : OrthonormalBasis D ℝ E) (q : Finset D) (P : Submodule ℝ E) : Prop :=
  ∀ x, Pᗮ.starProjection (b x) = gate q x • b x

theorem align (P : Submodule ℝ E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q : Finset (Fin (finrank ℝ E))),
      Aligned b q P := by
  classical
  obtain ⟨b,v,h⟩ := exists_diagonal Pᗮ.starProjection_isSymmetric
  refine ⟨b,univ.filter (fun i => b i ∈ Pᗮ),fun x => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next m => rw [one_smul,starProjection_eq_self_iff]; exact m
  next m =>
    rw [h.eval]
    have z : v x = 0 := by
      by_contra a
      have n : v x • b x ∈ Pᗮ := (h.eval x) ▸ Pᗮ.starProjection_apply_mem (b x)
      have u := Pᗮ.smul_mem (v x)⁻¹ n
      rw [inv_smul_smul₀ a] at u
      exact m u
    rw [z]

theorem Aligned.left (h : Aligned b q P) (x : D) (a : x ∈ q) : b x ∈ Pᗮ := by
  have u := h x
  rw [gate,ite_eq_left a,one_smul,starProjection_eq_self_iff] at u
  exact u

theorem Aligned.right (h : Aligned b q P) (x : D) (a : x ∉ q) : b x ∈ P := by
  have u := h x
  rw [gate,ite_eq_right a,zero_smul,starProjection_apply_eq_zero_iff,orthogonal_orthogonal] at u
  exact u

theorem Aligned.count (h : Aligned b q P) : qᶜ.card ≤ finrank ℝ P := by
  rw [← axis_rank b]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h.right _ (mem_compl.mp x.prop)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Coordinate arrays of a tensor with any chosen slot distinguished. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

def entries (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) (x : I → D) :=
  ⟪mat T (tails i D (splitAt i D x).2),b (x i)⟫

omit [DecidableEq D] in
theorem entries_energy (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) :
    energy (entries b i T) = ‖T‖^2 := by
  rw [pair_norm (tails i D),energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  have g (a : D) (z : {j // j ≠ i} → D) : (splitAt i D).symm (a,z) i = a :=
    congrArg Prod.fst ((splitAt i D).apply_symm_apply (a,z))
  simp only [entries,g,Equiv.apply_symm_apply,b.sum_sq_inner_left]

omit [DecidableEq D] in
theorem entries_sub (b : OrthonormalBasis D ℝ E) (i : I)
    (T U : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (T-U) x = entries b i T x - entries b i U x := by
  rw [entries,map_sub,sub_apply,inner_sub_left]; rfl

omit [DecidableEq D] in
theorem entries_sum (b : OrthonormalBasis D ℝ E) (i : I) {A : Type} [Fintype A]
    (T : A → E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (∑ a, T a) x = ∑ a, entries b i (T a) x := by
  simp only [entries,map_sum,sum_apply,sum_inner]

theorem masked_entry (h : Aligned b q P) (T : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (firstOp Pᗮ.starProjection T) x = gate q (x i)*entries b i T x := by
  have e (v : E) : ⟪Pᗮ.starProjection v,b (x i)⟫ = ⟪v,Pᗮ.starProjection (b (x i))⟫ :=
    Pᗮ.starProjection_isSymmetric _ _
  rw [entries,first_apply,e,h,real_inner_smul_right]; rfl

omit [DecidableEq D] in
theorem entries_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (i : I) (T : F) (x : I → D) :
    entries b i (focusAt b c i T) x = ⟪T,c x⟫ := by
  rw [← (focusAt b c i).inner_map_map T _,focus_basis]
  rw [entries,mat_inner]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The scalar pair matrices preserve the common exceptional space and its orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I} {T : E ⊗[ℝ] Tail i D}

theorem full_line (s : ScalarList J K) {x : E} (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have hQ : Q ≤ (fieldLine J K x)ᗮ := perp_symmetry (field_free s h)
  have l (z : E) (w : z ∈ Q) := fieldLine_le.mp (field_orthogonal s (hQ w))
  apply perp_symmetry
  refine sup_le (sup_le hQ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.1
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.1
  rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.2

theorem scalar_preserves (s : ScalarList J K) {x : E} (h : x ∈ forbidden J K Q) :
    fieldLine J K x ≤ forbidden J K Q := by
  obtain ⟨j,k,a,_⟩ := field_skew s
  have l (z : E) (w : z ∈ (forbidden J K Q)ᗮ) := fieldLine_le.mp (full_line s w)
  apply fieldLine_le.mpr
  rw [← orthogonal_orthogonal (forbidden J K Q)] at h
  have v := skew_preserves_orthogonal j (fun z w => (l z w).2.1) h
  have u := skew_preserves_orthogonal k (fun z w => (l z w).2.2.1) h
  have p := skew_preserves_orthogonal a (fun z w => (l z w).2.2.2) h
  rw [orthogonal_orthogonal] at h v u p
  exact ⟨h,v,u,p⟩

theorem unit_line (J K : E →L[ℝ] E) (v : UnitIndex J K) (x : E) :
    mat (unitTensor J K v) x ∈ fieldLine J K x := by
  have m : unitTensor J K v ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) v).prop
  obtain ⟨⟨a,b,c,d⟩,e⟩ := m
  rw [← e]
  change mat (vec _) x ∈ _
  rw [mat_vec]
  obtain ⟨w,u,g,k⟩ := (fieldLine_le (x := x) (J := J) (K := K)).mp le_rfl
  simp only [add_apply,smul_apply]
  exact add_mem (add_mem (add_mem (smul_mem _ _ w) (smul_mem _ _ u)) (smul_mem _ _ g))
    (smul_mem _ _ k)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Move one index from the row set to the traced coordinates of a flattening. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def rr (hi : i ∈ s) : ↥(s.erase i) ≃ {k : s // k ≠ ⟨i,hi⟩} where
  toFun j := ⟨⟨j.val,(mem_erase.mp j.prop).2⟩,fun h =>
    (mem_erase.mp j.prop).1 (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val,mem_erase.mpr ⟨fun h => j.prop (Subtype.ext h),j.val.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cc (hi : i ∈ s) : Vacant s ≃ {j : Vacant (s.erase i) // j ≠ ⟨i,notMem_erase _ _⟩} where
  toFun j := ⟨⟨j.val,fun h => j.prop (mem_erase.mp h).2⟩,fun h =>
    j.prop ((congrArg Subtype.val h).symm ▸ hi)⟩
  invFun j := ⟨j.val.val,fun h => j.val.prop (mem_erase.mpr ⟨fun u => j.prop (Subtype.ext u),h⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def peel (D : Type) (hi : i ∈ s) : (s → D) ≃ D × (↥(s.erase i) → D) :=
  (splitAt (⟨i,hi⟩ : s) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (rr hi).symm (Equiv.refl D)))

def back (D : Type) (hi : i ∈ s) :
    (Vacant (s.erase i) → D) ≃ D × (Vacant s → D) :=
  (splitAt (⟨i,notMem_erase _ _⟩ : Vacant (s.erase i)) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (cc hi).symm (Equiv.refl D)))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem move_layout (hi : i ∈ s) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    layout s T x z =
      layout (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  let w := (splitSet s D).symm (x,z)
  have a : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have l : (splitSet (s.erase i) D w).1 = (peel D hi x).2 := by
    funext j
    exact congrArg (fun p => p.1 ((rr hi j).val)) a
  have r : (splitSet (s.erase i) D w).2 = (back D hi).symm ((peel D hi x).1,z) := by
    apply (back D hi).injective
    rw [(back D hi).apply_symm_apply]
    exact Prod.ext (congrArg (fun p => p.1 ⟨i,hi⟩) a) (congrArg (fun p : (s → D) × (Vacant s → D) => p.2) a)
  rw [layout,layout,← l,← r,Prod.mk.eta,(splitSet _ _).symm_apply_apply]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! After moving one row to the columns its coordinate restriction can only lower the purity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [Fintype D] in
theorem mask_peel (hi : i ∈ s) (q : Finset D) (x : s → D) :
    mask q x = gate q (peel D hi x).1 * mask q (peel D hi x).2 := by
  let a : s := ⟨i,hi⟩
  unfold mask
  rw [← mul_prod_erase _ _ (mem_univ a)]
  congr 1
  rw [prod_subtype _ (p := fun j => j ≠ a) (by simp),← (rr hi).prod_comp]
  rfl

omit [Fintype I] [Fintype D] in
theorem move_table (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    table q s T x z = gate q (peel D hi x).1 *
      table q (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  rw [table,mask_peel hi,move_layout hi,table,mul_assoc]

def removeRow (hi : i ∈ s) (L : (s → D) → A → ℝ)
    (x : ↥(s.erase i) → D) (p : D × A) := L ((peel D hi).symm (p.1,x)) p.2

theorem remove_cost (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    mass (removeRow hi (table q s T)) ≤ pureCut q (s.erase i) T := by
  refine le_trans ?_ (mass_scale_col (table q (s.erase i) T)
    (fun z => gate q (back D hi z).1) (by intro z; unfold gate; split <;> norm_num))
  refine le_of_eq (mass_equiv (Equiv.refl _) (back D hi).symm ?_)
  intro a b
  rw [removeRow,move_table hi,(peel D hi).apply_symm_apply,(back D hi).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_update (hi : i ∈ s) (x : s → D) (a : D) :
    peel D hi (update x ⟨i,hi⟩ a) = (a,(peel D hi x).2) := by
  apply Prod.ext
  · exact update_self _ _ _
  funext j
  exact update_of_ne (rr hi j).prop _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Put two selected coordinates first and control their replacement in the original array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def twoFront (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (s → D) ≃ (D × D) × (↥((s.erase i).erase j) → D) :=
  (peel D hi).trans ((Equiv.prodCongr (Equiv.refl _) (peel D hj)).trans
    (Equiv.prodAssoc _ _ _).symm)

def twoBack (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (Vacant ((s.erase i).erase j) → D) ≃ (D × D) × (Vacant s → D) :=
  (back D hj).trans ((Equiv.prodCongr (Equiv.refl _) (back D hi)).trans
    (Equiv.prodAssoc _ _ _).symm)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_update (hi : i ∈ s) (hj : j ∈ s.erase i) (x : s → D) (a b : D) :
    update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b =
      (twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2) := by
  apply (twoFront D hi hj).eq_symm_apply.mpr
  let j' : s := ⟨j,(mem_erase.mp hj).2⟩
  let i' : s := ⟨i,hi⟩
  have ne : i' ≠ j' := fun h => (mem_erase.mp hj).1 (congrArg Subtype.val h.symm)
  apply Prod.ext
  · exact Prod.ext ((update_of_ne ne _ _).trans (update_self _ _ _)) (update_self _ _ _)
  funext k
  let v := ((rr hi ((rr hj k).val)).val)
  have d : v ≠ j' := fun h => (mem_erase.mp k.prop).1 (congrArg Subtype.val h)
  exact (update_of_ne d _ _).trans (update_of_ne (rr hi ((rr hj k).val)).prop _ _)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (x : s → D) (z : Vacant s → D) (a b : D) :
    update (update ((splitSet s D).symm (x,z)) i a) j b =
      (splitSet s D).symm ((twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2),z) := by
  let w := (splitSet s D).symm (x,z)
  have e : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have g (k : s) : w k.val = x k := congrArg (fun p => p.1 k) e
  rw [← front_update]
  apply (splitSet s D).eq_symm_apply.mpr
  apply Prod.ext
  · funext k
    change update (update w i a) j b k.val = update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b k
    by_cases h : j=k.val
    · rw [← h,update_self,show (⟨j,(mem_erase.mp hj).2⟩ : s) = k from Subtype.ext h,update_self]
    rw [update_of_ne (Ne.symm h),update_of_ne
      (show k ≠ (⟨j,(mem_erase.mp hj).2⟩ : s) from fun e => h (congrArg Subtype.val e.symm))]
    by_cases l : i=k.val
    · rw [← l,update_self,show (⟨i,hi⟩ : s) = k from Subtype.ext l,update_self]
    rw [update_of_ne (Ne.symm l),update_of_ne
      (show k ≠ (⟨i,hi⟩ : s) from fun e => l (congrArg Subtype.val e.symm)),g]
  funext k
  change update (update w i a) j b k.val = z k
  rw [update_of_ne (show k.val ≠ j from fun h => k.prop (h.symm ▸ (mem_erase.mp hj).2)),
    update_of_ne (show k.val ≠ i from fun h => k.prop (h.symm ▸ hi))]
  exact congrArg (fun p => p.2 k) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A common Bessel bound is paid twice for the sum of the reduced purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

omit [Fintype B] in
theorem carry (L : (B → ℝ) →ₗ[ℝ] C → ℝ) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) =
      ∑ j, energy (L (pair (flip U) (flip T) j)) := by
  rw [← area_flip]
  unfold area
  refine sum_congr rfl fun j _ => congrArg energy ?_
  have v : pair (flip U) (flip T) j = ∑ a, U a j • T a := by
    ext b
    simp [pair,flip]
  ext c
  rw [v,map_sum]
  simp [pair,flip,mul_comm]

theorem pair_bound (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) ≤ r * area (pair (flip U) (flip T)) := by
  rw [carry,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

theorem frame_bound {Y : Z → Type} [∀ i, Fintype (Y i)]
    (L : ∀ i, (B → ℝ) →ₗ[ℝ] Y i → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, ∑ i, energy (L i x) ≤ r * energy x)
    (T : A → B → ℝ) : ∑ i, mass (L i ∘ T) ≤ r^2 * mass T := by
  have u (i : Z) (x : B → ℝ) : energy (L i x) ≤ r * energy x :=
    (single_le_sum (f := fun j => energy (L j x)) (fun _ _ => ep _) (mem_univ i)).trans (k x)
  have p (i : Z) (_ : i ∈ univ) :
      mass (L i ∘ T) ≤ r * area (pair (flip (L i ∘ T)) (flip T)) := by
    rw [← mass_flip]
    exact pair_bound _ (u i) T _
  refine (sum_le_sum p).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rp
  simp only [carry]
  rw [sum_comm,← mass_flip,mass,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A contraction across a row and a column pays only one squared operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

def thread (A : Type) (M : D → D → ℝ) :
    (D × A → ℝ) →ₗ[ℝ] D × A → ℝ where
  toFun v x := ∑ j, M x.1 j * v (j,x.2)
  map_add' := by intro v w; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by intro s v; ext; simp [mul_sum,mul_left_comm]

theorem thread_energy (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j * x j) ≤ r*energy x) (x : D × A → ℝ) :
    energy (thread A M x) ≤ r*energy x := by
  rw [energy,energy,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset A)) (f := fun i a => x (i,a)^2),
    mul_sum]
  exact sum_le_sum fun a _ => cost (fun j => x (j,a))

theorem mass_change (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) :
    mass (L ∘ T) ≤ r^2 * mass T := by
  simpa using frame_bound (Y := fun _ : Unit => C) (fun _ => L) rp
    (fun x => by simpa using k x) T

theorem cross_cost (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : B → D × A → ℝ) (U : C → D × A → ℝ) :
    2 * area (pair (thread A M ∘ T) U) ≤ r*(mass T + mass U) := by
  apply le_of_mul_le_mul_left _ p
  have a := gram_amgm (thread A M ∘ T) U r
  have b := mass_change (thread A M) p.le (thread_energy M cost) T
  linarith only [a,b]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Trace a pair of specified slots, keeping the original domain with its natural normalization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

def traceAt (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) (x : I → D) :=
  ∑ a, ∑ b, M a b*T (update (update x i a) j b)

def compress (M : D → D → ℝ) (i j : I) : ((I → D) → ℝ) →ₗ[ℝ] (I → D) → ℝ where
  toFun T x := traceAt M i j T x / Fintype.card D
  map_add' := by intro x y; ext; simp [traceAt,mul_add,sum_add_distrib,add_div]
  map_smul' := by intro s x; ext; simp [traceAt,← mul_div_assoc,mul_sum,mul_left_comm]

def term (M : D → D → ℝ) (i j : I) (X : (I → D) → ℝ) (x : I → D) :=
  M (x i) (x j)*X x

def Ignores (i : I) (X : (I → D) → ℝ) := ∀ x a, X (update x i a) = X x

omit [Fintype I] in
theorem ignores_trace (M : D → D → ℝ) (h : i ≠ j) (T : (I → D) → ℝ) :
    Ignores i (traceAt M i j T) ∧ Ignores j (traceAt M i j T) := by
  constructor
  · intro x a; simp only [traceAt,update_idem]
  intro x a
  simp only [traceAt,update_comm h.symm (f := x),update_idem]

theorem trace_dual (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (T : (I → D) → ℝ) (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * ∑ x, T x*term M i j X x =
      ∑ x, traceAt M i j T x * X x := by
  rw [← update_twice i j]
  simp only [term,traceAt,mul_sum,update_of_ne h,update_self,b _ _,a _ _,mul_assoc,
    mul_comm]

theorem term_self (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * energy (term M i j X) = area M * energy X := by
  rw [energy,← update_twice i j,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [area,energy,term,mul_pow,update_of_ne h,update_self,b _ _,a _ _,sum_mul]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
