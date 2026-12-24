/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndAnchoredCover
public import PowerGap.TightEndArrayWords
public import PowerGap.TightEndGramOptionTrace
public import PowerGap.TightEndGramTrace
public import PowerGap.TightEndMatTensor
public import PowerGap.TightEndProjectionCapture
public import PowerGap.TightEndRowContraction
public import PowerGap.TightEndThreeSlots
public import PowerGap.TightEndWalshTags

/-! Split the extra slot from any row set that contains it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def included (S : Finset I) : Option S ≃ (↥(insertNone S)) where
  toFun
    | none => ⟨none,by simp⟩
    | some i => ⟨some i.val,some_mem_insertNone.mpr i.prop⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some j,h⟩ => some ⟨j,some_mem_insertNone.mp h⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|j,h⟩ <;> rfl

def excluded (S : Finset I) : Vacant S ≃ Vacant (insertNone S) where
  toFun i := ⟨some i.val,fun h => i.prop (some_mem_insertNone.mp h)⟩
  invFun
    | ⟨none,h⟩ => False.elim (h (by simp))
    | ⟨some j,h⟩ => ⟨j,fun k => h (some_mem_insertNone.mpr k)⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_|j,h⟩
    · exact False.elim (h (by simp))
    rfl

def rowSlots (S : Finset I) (D : Type) : (insertNone S → D) ≃ D × (S → D) :=
  (Equiv.arrowCongr (included S).symm (Equiv.refl D)).trans (optionSlots _ _)

def colSlots (S : Finset I) (D : Type) : (Vacant (insertNone S) → D) ≃ (Vacant S → D) :=
  Equiv.arrowCongr (excluded S).symm (Equiv.refl D)

omit [Fintype I] [Fintype D] [DecidableEq I] in
theorem mask_option (q : Finset D) (S : Finset I) (x : insertNone S → D) :
    mask q x = gate q (rowSlots S D x).1 * mask q (rowSlots S D x).2 := by
  rw [mask,← (included S).prod_comp,Fintype.prod_option]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_option (S : Finset I) (x : insertNone S → D) (y : Vacant (insertNone S) → D) :
    (splitSet (insertNone S) D).symm (x,y) ∘ some =
      (splitSet S D).symm ((rowSlots S D x).2,colSlots S D y) := by
  have e := (splitSet (insertNone S) D).apply_symm_apply (x,y)
  apply (splitSet S D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact congrArg (fun p => p.1 (included S (some i))) e
  exact congrArg (fun p => p.2 (excluded S j)) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Projecting the output and the selected input slots in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def outputRows (S : Finset I) (x : (S → D) × D) (y : Vacant S → D) :=
  ⟪v ((splitSet S D).symm (x.1,y)), b x.2⟫

omit [DecidableEq D] in
theorem output_mass (S : Finset I) :
    mass (outputRows b v S) = purity (splitSet S D) v := by
  have e (x y : S → D) (i j : D) :
      pair (outputRows b v S) (outputRows b v S) (x,i) (y,j) =
        ⟪mat (mixedRows (splitSet S D) v v (x,y)) (b j), b i⟫ := by
    rw [pair,mixedRows_basis,sum_inner]
    exact sum_congr rfl fun z _ => by rw [real_inner_smul_left,mul_comm];rfl
  rw [← mixedMass_self,mixedMass,Fintype.sum_prod_type,mass,area,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [energy,Fintype.sum_prod_type,e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm,pair_norm b]
  exact sum_congr rfl fun j _ => b.sum_sq_inner_left _

omit [Fintype I] [Fintype D] in
theorem split_walsh (q : Finset D) (S : Finset I) (x : S → D) (y : Vacant S → D) :
    walshMask q S ((splitSet S D).symm (x,y)) = mask q x := by
  rw [walshMask,prod_subtype _ (p := fun j => j ∈ S) (fun _ => Iff.rfl),mask]
  have h := (splitSet S D).apply_symm_apply (x,y)
  exact prod_congr rfl fun i _ => congrArg (fun p => gate q (p.1 i)) h

theorem scalar_purity (S : Finset I) (h : Aligned b q P) :
    values q (scalars b v) (insertNone S) =
      purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) := by
  rw [← output_mass b,values,pureCut]
  refine mass_equiv ((rowSlots S D).trans (Equiv.prodComm _ _)) (colSlots S D) fun x y => ?_
  have k : (splitSet (insertNone S) D).symm (x,y) none = (rowSlots S D x).1 :=
    congrArg (fun p => p.1 (included S none)) ((splitSet (insertNone S) D).apply_symm_apply (x,y))
  have a (u w : E) : ⟪Pᗮ.starProjection u,w⟫ = ⟪u,Pᗮ.starProjection w⟫ :=
    Pᗮ.starProjection_isSymmetric u w
  simp only [table,layout,scalars,mask_option,k,split_option,outputRows,screened,split_walsh,
    Equiv.trans_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    Function.comp_apply,real_inner_smul_left,a]
  rw [h,real_inner_smul_right]
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Recover the screened purity sum in the original tensor indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

theorem option_sum {β : ℝ} (p : 0 ≤ β) (h : Aligned b q P) :
    ∑ S ∈ (univ : Finset I).powerset.erase ∅, β^S.card*
        purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) ≤
      weight β (surplus (mark none (values q (scalars b v)))) := by
  let f : Finset I → Finset (Option I) := fun S => S.map Function.Embedding.some
  let T := (univ : Finset I).powerset.erase ∅
  let g (S : Finset (Option I)) := β^S.card*surplus (mark none (values q (scalars b v))) S
  have w : ∑ B ∈ T.image f, g B ≤ ∑ B, g B := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun B _ _ => mul_nonneg (pow_nonneg p _)
      (surplus_pos (mark_pos _ (values_pos q (scalars b v))) B)
  rw [sum_image (fun _ _ _ _ e => Finset.map_inj.mp e)] at w
  refine le_trans (le_of_eq ?_) w
  refine sum_congr rfl fun S hs => ?_
  have a : f S ≠ ∅ := by simpa [f] using (mem_erase.mp hs).1
  have c : none ∉ f S := by simp [f]
  have d : insert none (f S) = insertNone S := by
    ext o
    cases o <;> simp [f]
  dsimp only [g]
  rw [← scalar_purity b v S h,surplus,ite_eq_right a,mark,omitOne,ite_eq_right c,d]
  simp only [card_map]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Variance of the sampled covariance with a variable order of tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}

theorem tier_variance (a : Ready big n h l U J K)
    {u : ℕ} {ε : ℝ} (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 493960) (tower t 493840)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    (univ.expect fun u : I → Table (Fin (t^m)) D =>
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2) ≤
        (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E) / 2 := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have w := screened_variance (Fin (t^m)) tag ((forbidden J K Q)ᗮ.starProjection ∘ v)
  rw [Fintype.card_fin] at w
  have p : 0 ≤ 2/power t m := div_nonneg (by norm_num) (power_pos big _).le
  refine w.trans ((option_sum b v p good).trans ?_)
  have count : Fintype.card (Option I) ≤ 2*t^L := by
    rw [Fintype.card_option]
    have := Nat.one_le_pow L t tp
    omega
  have y := tier_purity a tier rg dim count rank good captures
    ((scalar_energy b v).le.trans norm) (gate_flat b v _ (by exact (pow_pos tp k).trans_le dim) flat)
    (scalar_harmonic b v harm)
    (fun V hv => scalar_motion b v c V _ (fix V hv))
  exact variance_target big ((power_pos big _).trans_le (Nat.cast_le.mpr dim)) y

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Select the simultaneous lists of signed test vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}
theorem tier_lists (a : Ready big n h l U J K)
    {u : ℕ} {ε : ℝ} (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 493960) (tower t 493840)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    ∃ u : I → Table (Fin (t^m)) D,
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2 ≤
        (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E) ∧
      padEnergy (taggedRows f u) v ≤
        4*Fintype.card (I → Fin (t^m) × (WalshBits D → Bool)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have e := tier_variance c a tier rg dim ord rank good captures norm flat fix harm tag
  have d := dim.trans_eq (Module.finrank_eq_card_basis b.toBasis)
  have en := walsh_pad_bound (Fin (t^m)) tag norm (tier_pad big ord rg d)
  have dp := (power_pos big _).trans_le (Nat.cast_le.mpr dim : power t k ≤ (finrank ℝ E:ℝ))
  have p := mul_pos (inv_pos.mpr (power_pos big 3000521)) (div_pos (power_pos big 3000001) dp)
  obtain ⟨u,x,y⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) v) e en
  exact ⟨u,x.trans_eq (mul_div_cancel₀ _ (by norm_num)),y.trans_eq (by ring)⟩
end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The projected variance allows a spectral cut of rank at most the dimension divided by t to power 511. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d r : ℕ}

theorem fitted_scale (big : 6000001 ≤ t) (x : ℝ) :
    (x * power t 3000001 * (power t 3000521)⁻¹) * power t 520 = x := by
  rw [mul_assoc x,← div_eq_mul_inv, mul_assoc,div_mul_eq_mul_div,power_mul,
    div_self (power_pos big 3000521).ne',mul_one]

theorem combined_fitted_scale (big : 6000001 ≤ t) {x y : ℝ} {u : ℕ}
    (rank : power t (u+570) ≤ x) (fit : y*power t 520 ≤ x) :
    (2*power t (u+50) + 2*y)*power t 519 ≤ x := by
  have a := (power_gain big (by omega : (u+50)+519 < (u+570))
    (by norm_num : (4:ℝ) ≤ 6000001)).trans rank
  rw [← power_mul] at a
  have b := power_gain big (by decide : 519 < 520)
    (by norm_num : (4:ℝ) ≤ 6000001)
  by_cases h : 0 ≤ y
  · linarith only [a,fit,mul_le_mul_of_nonneg_left b h]
  linarith only [a,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (power_pos big 519).le,
    (power_pos big _).le.trans rank]

open ContinuousLinearMap TensorProduct
variable {X L E : Type} [Finite L] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E} {i h : ℕ} {big : 6000001 ≤ t}
  {v : X → E} {Y : E ⊗[ℝ] E}

theorem sampled_fitted (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 493960))
    (near : ‖Y-raw v‖^2 ≤
      (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)) :
    ‖vec (defect Y)‖^2 * power t 519 ≤ (finrank ℝ E:ℝ) := by
  let d : ℝ := finrank ℝ E
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have e : vec (defect Y) = vec (defect (raw v)) + d • (raw v-Y) := by
    simp only [defect,vec_sub,vec_smul,vec_mat,d,smul_sub]
    abel
  have h : power t ((splitSize t (finrank ℝ E))+570) ≤ (finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (split_power big a.rank (by omega))
  have b : ‖d • (raw v-Y)‖^2 * power t 520 ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg dp,mul_pow,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (scale_cancel ((power_pos big _).trans_le h) near)
      (power_pos big _).le).trans_eq (fitted_scale big d)
  rw [e]
  exact (mul_le_mul_of_nonneg_right ((norm_pair_sq _ _).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (defect_fit a norm flat fixed) (by norm_num : (0:ℝ) ≤ 2)) _))
    (power_pos big _).le).trans (combined_fitted_scale big h b)

theorem fitted_rank (big : 6000001 ≤ t) {p q : ℕ}
    (rank : t^2094996 ≤ d) (cost : p*t^511 ≤ d) (w : q ≤ t^(splitSize t d)) :
    (p+2*q)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : q*t^509 ≤ d := by
    refine (Nat.mul_le_mul_right _ w).trans ?_
    rw [← pow_add]
    exact split_power big rank (by omega)
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (q*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The projected covariance error changes the unprojected spectral cut by at most twice the exceptional rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct Submodule
variable {I D M₀ : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M₀]

def adjustedSample (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :=
  raw v + (sampled u (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v))

theorem projected_sample (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :
    mat (sampled u (Q.starProjection ∘ v) - raw (Q.starProjection ∘ v)) =
    Q.starProjection * mat (sampled u v - raw v) * Q.starProjection := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,inner_starProjection_left_eq_right,mat_inner,mat_inner]
  simp only [sampled,mix,raw,inner_sub_left,sum_inner,real_inner_smul_left,pairs,
    Function.comp_apply,inner_tmul,inner_starProjection_left_eq_right]

theorem adjusted_symmetric (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :
    (defect (adjustedSample Q u v)).toLinearMap.IsSymmetric := by
  let y := Qᗮ.starProjection ∘ v
  have h (x z : E) :
      ⟪mat (adjustedSample Q u v) x,z⟫ = ⟪x,mat (adjustedSample Q u v) z⟫ := by
    have a : ⟪mat (raw v) x,z⟫ = ⟪x,mat (raw v) z⟫ := raw_symm _ x z
    have b : ⟪mat (raw y) x,z⟫ = ⟪x,mat (raw y) z⟫ := raw_symm _ x z
    have c : ⟪mat (sampled u y) x,z⟫ = ⟪x,mat (sampled u y) z⟫ := sample_symm _ _ x z
    change ⟪mat (raw v + (sampled u y - raw y)) x,z⟫ = ⟪x,mat (raw v + (sampled u y - raw y)) z⟫
    simp only [map_add,map_sub,add_apply,sub_apply,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,a,b,c]
  intro x z
  change ⟪x-(finrank ℝ E : ℝ) • mat (adjustedSample Q u v) x,z⟫ =
    ⟪x,z-(finrank ℝ E : ℝ) • mat (adjustedSample Q u v) z⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h]

theorem adjusted_difference (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E)
    (f : x ∈ Qᗮ) (g : mat (sampled u v - raw v) x ∈ Qᗮ) :
    defect (adjustedSample Q u v) x = defect (sampled u v) x := by
  have y : mat (adjustedSample Q u v) x = mat (sampled u v) x := by
    rw [adjustedSample,map_add,add_apply,projected_sample,mul_apply_eq_comp,mul_apply_eq_comp,
      starProjection_eq_self_iff.mpr f,starProjection_eq_self_iff.mpr g,map_sub,sub_apply,add_sub_cancel]
  rw [defect,defect,sub_apply,sub_apply,smul_apply,smul_apply,y]

theorem adjusted_cut (P Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E)
    {δ : ℝ} (e : ‖defect (adjustedSample Q u v) * Pᗮ.starProjection‖ ≤ δ) :
    ∃ W : Submodule ℝ E, finrank ℝ W ≤ finrank ℝ P + 2*finrank ℝ Q ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ δ := by
  let N := adjoint (mat (sampled u v - raw v))
  let L := Q.map N.toLinearMap
  let W := P ⊔ (Q ⊔ L)
  have r : finrank ℝ L ≤ finrank ℝ Q := finrank_map_le _ _
  have j : finrank ℝ W ≤ finrank ℝ P + 2*finrank ℝ Q := by
    have i := finrank_sup_add_finrank_inf_eq P (Q ⊔ L)
    have k := finrank_sup_add_finrank_inf_eq Q L
    unfold W
    omega
  refine ⟨W,j,?_⟩
  have q : defect (sampled u v) * Wᗮ.starProjection =
      defect (adjustedSample Q u v) * Pᗮ.starProjection * Wᗮ.starProjection := by
    ext z
    have h := Wᗮ.starProjection_apply_mem z
    have a := orthogonal_le (show P ≤ W from le_sup_left) h
    have b := orthogonal_le (show Q ≤ W from le_trans le_sup_left le_sup_right) h
    have c := orthogonal_le (show L ≤ W from le_trans le_sup_right le_sup_right) h
    rw [mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr a]
    symm
    apply adjusted_difference _ _ _ b
    apply (mem_orthogonal _ _).mpr
    intro x hx
    rw [← adjoint_inner_left]
    exact (mem_orthogonal _ _).mp c _ (show N x ∈ L from ⟨x,hx,rfl⟩)
  rw [q]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Wᗮ.starProjection_norm_le).trans e)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Unprojected spectral cut obtained by adding the exceptional space and one image of it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct Submodule
variable {I D M₀ : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M₀]
  {t i h : ℕ} {big : 6000001 ≤ t} {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)]
  {s : Finset A₀} {R : A₀ → Rot E} {Q : Submodule ℝ E}
  {v : (I → D) → E} {u : I → Table M₀ D}

set_option exponentiation.threshold 25000000

theorem fitted_cut (a : Ready big i h s R J K) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s R) id v (blockTrack t i h*tower t 493960))
    (near : ‖sampled u (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v)‖^2 ≤
      (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)) :
    ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹ := by
  have y := sampled_fitted (Y := adjustedSample Q u v) a norm flat fixed
    (by rwa [adjustedSample,add_sub_cancel_left])
  obtain ⟨P,r,c⟩ := tilt_discard (m := 511) big (adjusted_symmetric Q u v) y
  obtain ⟨W,w,e⟩ := adjusted_cut P Q u v c
  exact ⟨W,(Nat.mul_le_mul_right _ w).trans (fitted_rank big a.rank r rank),e⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Recording and perturbation bounds for the repeated lists. Only the perturbation uses their full size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000

variable {t a m d : ℕ}

theorem walsh_card (M D : Type) [Fintype M] [Fintype D] [Nonempty D]
    (dim : Fintype.card D ≤ t^3000001) (bound : Fintype.card M ≤ t^3000001) :
    Fintype.card (M × (WalshBits D → Bool)) ≤ t^3000001 * (2*t^3000001) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul bound ((bits_small D).trans (Nat.mul_le_mul_left _ dim))

theorem walsh_cost (big : 6000001 ≤ t) (size : m ≤ t^3000001 * (2*t^3000001))
    (dim : d ≤ t^3000001) :
    (m:ℝ)*(d*(2*(tower t 9)⁻¹)) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have x := strong_dim big (le_refl (t^3000001)) 6 (by decide)
  have y := strong_dim big dim 6 (by decide)
  have l : 2 ≤ tower t 6 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 6 (by decide))
  have u : (m:ℝ) ≤ (↑(t^3000001 : ℕ):ℝ) * (2*↑(t^3000001 : ℕ)) := by exact_mod_cast size
  refine le_trans ?_ (tower_raise big (by decide : 6 < 9) (by omega : 6 ≤ t))
  have v := u.trans (mul_le_mul x (mul_le_mul l x (by positivity) (tower_pos _ _).le)
    (by positivity) (tower_pos _ _).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul v y
    (by positivity) (by positivity)) l (by norm_num) (by positivity)) (tower_pos _ _).le).trans ?_
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Conjugating the recorded letters by a short word increases the projection error linearly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {L : Type} {s r : Finset L} {F : L → Rot E} {D : Finset (Rot E)}
  [DecidableEq (Rot E)] {q : ℕ} {W : Rot E} {t i h : ℕ} {big : 6000001 ≤ t}
omit [FiniteDimensional ℝ E]

theorem stable_word (f : Fixed D id A ε) (w : W ∈ D^q) :
    ‖A-act W A‖ ≤ (q:ℝ)*ε := by
  induction q generalizing W with
  | zero =>
    rw [pow_zero] at w
    have e : W = 1 := mem_singleton.mp w
    simp [e,act]
  | succ q ih =>
    rw [pow_succ'] at w
    obtain ⟨U,hu,Y,hy,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,act_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (act U A) _).trans (add_le_add ?_ ?_)
    · have z := f _ hu
      rw [commError_as_conjugate] at z
      exact z
    rw [act_isometry]
    exact ih hy

theorem stable_letter (f : Fixed (relatives s F) id A ε)
    (w : W ∈ (relatives s F)^q) {x y : L} (hx : x ∈ s) (hy : y ∈ s) :
    commError A ((F x*W)⁻¹*(F y*W)) ≤ (2*(q:ℝ)+1)*ε := by
  have h := f _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩ :
    (F x)⁻¹*F y ∈ relatives s F)
  rw [id,comm_relative] at h
  rw [comm_relative,act_mul,act_mul,show (2*(q:ℝ)+1)*ε = q*ε+ε+q*ε by ring]
  refine (three_distances _ _ (act (F x) A) (act (F y) A)).trans
    (add_le_add (add_le_add ?_ h) ?_)
  · rw [act_isometry,norm_sub_rev]
    exact stable_word f w
  rw [act_isometry,norm_sub_rev]
  exact stable_word f w

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Freeze an invariant subspace by recording the compressed action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {L : Type} {s r : Finset L} {F : L → Rot E} {D : Finset (Rot E)}
  [DecidableEq (Rot E)] {q : ℕ} {W : Rot E} {t i h : ℕ} {big : 6000001 ≤ t}
variable [Finite L] {l : ℕ} {ρ : ℝ}

theorem freeze_relative (ne : r.Nonempty) (inc : r ⊆ s)
    (f : Fixed (relatives s F) id P.starProjection ε) (w : W ∈ (relatives s F)^q)
    (p : 0 ≤ δ) (bd : (2*(q:ℝ)+1)*ε ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ τ)
    (ρ : ℝ) :
    ∃ z ⊆ r, z.Nonempty ∧
      price r F ρ ≤ 2^((l+3)*(finrank ℝ P)^2)*price z F ρ ∧
      ∀ a ∈ z, ∀ c ∈ z, ∀ v ∈ P, ‖((F a*W)⁻¹*(F c*W)) v-v‖ ≤ τ*‖v‖ := by
  obtain ⟨x,hx⟩ := ne
  let B := fun a => (F x*W)⁻¹*(F a*W)
  have fixed : Fixed r B P.starProjection δ :=
    fun a ha => (stable_letter f w (inc hx) (inc ha)).trans bd
  obtain ⟨g,c,h⟩ := record fixed p fit le_rfl
  obtain ⟨z,sub,n,keep,k⟩ := select_color g r (fun a => op (F a)) ρ ⟨x,hx⟩
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ c),fun a ha y hy v hv => ?_⟩
  have m := h y (sub hy) a (sub ha) (k y hy a ha) ⟨v,hv⟩
  change ‖(F x*W).symm ((F y*W) v)-(F x*W).symm ((F a*W) v)‖ ≤ τ*‖v‖ at m
  rw [← map_sub,LinearIsometryEquiv.norm_map] at m
  rw [← (F a*W).norm_map (((F a*W)⁻¹*(F y*W)) v-v),map_sub]
  change ‖(F a*W) ((F a*W).symm ((F y*W) v))-(F a*W) v‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

theorem freeze_precision (big : 6000001 ≤ t) :
    ((2:ℝ)^(t^10))⁻¹+2*(tower t 493750)⁻¹ ≤ (tower t 9)⁻¹ := by
  have a := tower_mono big (by decide : 10 ≤ 493750)
  have p := tower_pos t 10
  have b := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big 9 (by decide))
  change (tower t 10)⁻¹+_ ≤ _
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (inv_anti₀ p a) (by norm_num))) |>.trans ?_
  rw [← one_add_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ p (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right (show 1+2 ≤ tower t 9 by norm_num; exact b) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Split a repeated row into its sampled part and a combination of the exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}

omit [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] in
theorem common_tag (h : GoodTag q f) : ∃ z, ∀ x ∈ q, f x = z := by
  rcases q.eq_empty_or_nonempty with e|⟨y,g⟩
  · exact ⟨fun _ => false,by simp [e]⟩
  exact ⟨f y,fun x s => (h x y).mpr (.inr ⟨s,g⟩)⟩

def goodProbe (b : OrthonormalBasis D ℝ E) (q : Finset D) (u : Table M D) (m : M) :=
  (Fintype.card D : ℝ)⁻¹ • ∑ x ∈ q, signAt u (m,x) • b x

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq D] in
theorem good_probe_norm [Nonempty D] (b : OrthonormalBasis D ℝ E) (q : Finset D)
    (u : Table M D) (m : M) : ‖goodProbe b q u m‖ ≤ 1 := by
  rw [goodProbe,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,sign_norm,b.orthonormal.norm_eq_one,one_mul,sum_const,nsmul_eq_mul,mul_one]
    using (Nat.cast_le.mpr (card_le_univ q) : (q.card:ℝ) ≤ Fintype.card D)

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq L] in
theorem probe_split (b : OrthonormalBasis D ℝ E) (u : Table M D)
    {z : L → Bool} (h : ∀ x ∈ q, f x = z) (m : M) (w : L → Bool) :
    probe b (tagged f u) (m,w) = walsh z w • goodProbe b q u m +
      (Fintype.card D : ℝ)⁻¹ • ∑ x ∈ qᶜ, signAt (tagged f u) ((m,w),x) • b x := by
  unfold probe signedRow
  rw [← sum_add_sum_compl q,smul_add,goodProbe,smul_comm (walsh z w)]
  congr 2
  rw [smul_sum]
  apply sum_congr rfl
  intro x hx
  rw [tagged_sign,h x hx,smul_comm,smul_smul]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Record each exceptional direction once across all slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq L] in
theorem tagged_probe_change [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : Table M D)
    (tag : GoodTag q f) (p : 0 ≤ δ) (m : M) (w : L → Bool)
    (free : ‖V (goodProbe b q u m)-goodProbe b q u m‖ ≤ δ)
    (fix : ∀ x ∈ qᶜ, ‖V (b x)-b x‖ ≤ δ) :
    ‖V (probe b (tagged f u) (m,w))-probe b (tagged f u) (m,w)‖ ≤ 2*δ := by
  obtain ⟨z,h⟩ := common_tag tag
  rw [probe_split b u h,map_add,add_sub_add_comm,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,walsh_abs,one_mul]
    exact free
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have le := sum_le_sum (s := qᶜ) fix
  simp only [sum_const,nsmul_eq_mul] at le
  simp only [map_smul,← smul_sub,norm_smul,sign_norm,one_mul]
  exact le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) p)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
