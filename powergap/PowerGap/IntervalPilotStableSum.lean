/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotFittedScale
public import PowerGap.IntervalPilotGramTail
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotRecord
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.IntervalPilotResponse
public import PowerGap.IntervalPilotScaledRoom
public import PowerGap.PilotPrelude

/-! The projected covariance error changes the unprojected spectral cut by at most twice the exceptional rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Unprojected spectral cut obtained by adding the exceptional space and one image of it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

theorem fitted_cut (a : Ready big i h s R J K) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s R) id v (blockTrack t i h*tower t 20760))
    (near : ‖sampled u (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v)‖^2 ≤
      (power t 300521)⁻¹ * samplingScale (power t 300001) (finrank ℝ E)) :
    ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹ := by
  have y := sampled_fitted (Y := adjustedSample Q u v) a norm flat fixed
    (by rwa [adjustedSample,add_sub_cancel_left])
  obtain ⟨P,r,c⟩ := tilt_discard (m := 511) big (adjusted_symmetric Q u v) y
  obtain ⟨W,w,e⟩ := adjusted_cut P Q u v c
  exact ⟨W,(Nat.mul_le_mul_right _ w).trans (fitted_rank big a.rank r rank),e⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recording and perturbation bounds for the repeated lists. Only the perturbation uses their full size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable {t a m d : ℕ}

theorem walsh_card (M D : Type) [Fintype M] [Fintype D] [Nonempty D]
    (dim : Fintype.card D ≤ t^300001) (bound : Fintype.card M ≤ t^300001) :
    Fintype.card (M × (WalshBits D → Bool)) ≤ t^300001 * (2*t^300001) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul bound ((bits_small D).trans (Nat.mul_le_mul_left _ dim))

theorem walsh_cost (big : 6000001 ≤ t) (size : m ≤ t^300001 * (2*t^300001))
    (dim : d ≤ t^300001) :
    (m:ℝ)*(d*(2*(tower t 9)⁻¹)) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have x := projected_dim big (le_refl (t^300001)) 6 (by decide)
  have y := projected_dim big dim 6 (by decide)
  have l : 2 ≤ tower t 6 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 6 (by decide))
  have u : (m:ℝ) ≤ (↑(t^300001 : ℕ):ℝ) * (2*↑(t^300001 : ℕ)) := by exact_mod_cast size
  refine le_trans ?_ (tower_raise big (by decide : 6 < 9) (by omega : 6 ≤ t))
  have v := u.trans (mul_le_mul x (mul_le_mul l x (by positivity) (tower_pos _ _).le)
    (by positivity) (tower_pos _ _).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul v y
    (by positivity) (by positivity)) l (by norm_num) (by positivity)) (tower_pos _ _).le).trans ?_
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Conjugating the recorded letters by a short word increases the projection error linearly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Freeze an invariant subspace by recording the compressed action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1500000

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
    ((2:ℝ)^(t^10))⁻¹+2*(tower t 20550)⁻¹ ≤ (tower t 9)⁻¹ := by
  have a := tower_mono big (by decide : 10 ≤ 20550)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Split a repeated row into its sampled part and a combination of the exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Record each exceptional direction once across all slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Freeze all exceptional coordinates once by recording a square compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
  {A : Type} [Finite A] {s r : Finset A} [DecidableEq (Rot E)]
  {U : A → Rot E} {W : Rot E} {t i h n : ℕ} {P : Submodule ℝ E}

set_option exponentiation.threshold 1500000

omit [DecidableEq I] [DecidableEq L] in
theorem freeze_tagged_stable [Nonempty D] (big : 6000001 ≤ t)
    (ne : r.Nonempty) (inc : r ⊆ s) (hw : W ∈ (relatives s U)^n)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (tag : GoodTag q f)
    (bad : ∀ x ∉ q, b x ∈ P) (stable : Fixed (relatives s U) id P.starProjection δ)
    (bd : (2*(n:ℝ)+1)*δ ≤ (tower t 20550)⁻¹)
    (ρ : ℝ) :
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ρ ≤ 2^((t^10+3)*(finrank ℝ P)^2+(t^9+3)*(Fintype.card (I × M)*finrank ℝ E))*price z U ρ ∧
      ∀ a ∈ z, ∀ c ∈ z, ∀ i j,
        ‖((U a*W)⁻¹*(U c*W)) (probe b (tagged f (u i)) j)-probe b (tagged f (u i)) j‖ ≤
          2*((2:ℝ)^(t^9))⁻¹ := by
  obtain ⟨y,sub,good,keep,k⟩ := freeze_relative ne inc stable hw
    (inv_pos.mpr (tower_pos _ _)).le bd (freeze_precision big) ρ
  let T := I × M
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b q (u p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨z,s',n',g,k'⟩ := fix_tuple good U (fun x => W (v (e.symm x)))
    (fun x => (W.norm_map _).le.trans (vn _)) (t^9) ρ
  refine ⟨z,s'.trans sub,n',?_,fun a ha c hc i j => ?_⟩
  · rw [pow_add,mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ g)
  have m (p : T) : ‖((U a*W)⁻¹*(U c*W)) (v p)-v p‖ ≤ ((2:ℝ)^(t^9))⁻¹ := by
    have d := k' c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (U a*W).norm_map,map_sub]
    change ‖(U a*W) ((U a*W).symm ((U c*W) (v p)))-(U a*W) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b _ tag (by positivity) j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := k a (s' ha) c (s' hc) _ (bad _ (mem_compl.mp hx))
  rwa [b.orthonormal.norm_eq_one,mul_one] at l

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A second, scalar invariant cut fits before the next rigidity threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1500000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d : ℕ}

theorem stable_dim (big : 6000001 ≤ t) (large : t^287396 ≤ d) :
    5*t^(splitSize t d) ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big large (by omega)))

theorem stable_fee {m n : ℕ} {b : ℝ} (big : 6000001 ≤ t) (dim : d ≤ t^300001)
    (l : 20690 ≤ m) (u : m < n) (b₀ : 0 ≤ b) (price : b ≤ tower t m) :
    (d:ℝ)^2 * (((tower t 20690)⁻¹)⁻¹*(b*(blockTrack t i h*tower t m))) ≤
      blockTrack t i h*tower t n := by
  let B := tower t m
  have bp : 0 < B := tower_pos _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  rw [inv_inv]
  calc
    _ ≤ B^2 * (B*(B*(blockTrack t i h*B))) := by
      have w := tower_pos t 20690
      have z := tower_pos t m
      have f := projected_dim big dim m (by omega)
      have c := tower_mono big l
      gcongr
    _ = blockTrack t i h*B^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big u (by omega)) p

theorem stable_limit (big : 6000001 ≤ t) (st : h ≤ 2) :
    blockTrack t i h*tower t 20775 ≤ (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 20835
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 20835 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p) c
  have r : tower t 20775 ≤ B := tower_mono big (by decide)
  linarith only [r,bp,show B ≤ B^6 from le_self_pow₀ bp (by decide)]

theorem stable_relax (big : 6000001 ≤ t) :
    (tower t 20670)⁻¹+(tower t 20670)⁻¹ ≤ (tower t 20640)⁻¹ := by
  rw [← two_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have u : 2 ≤ tower t 20640 := le_trans (by norm_num) (tower_big big _ (by decide))
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem stable_small (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    tower t 20680*((d:ℝ)*(tower t 20690)⁻¹) ≤ ((tower t 20670)⁻¹)^2/4 := by
  let B := tower t 20680
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 20680 (by decide))
  have d' : (d:ℝ) ≤ B := projected_dim big dim 20680 (by decide)
  have a : tower t 20670 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 20670
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem stable_large (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    (d:ℝ) < tower t 20680*(((tower t 20670)⁻¹)^2/4) := by
  let B := tower t 20670
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 20670 (by decide))
  have d' : (d:ℝ) ≤ B := projected_dim big dim 20670 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An unnormalized average over the real, complex or quaternionic scalar directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

def enlarge (J A : E →L[ℝ] E) := A + J*A*adjoint J

theorem enlarge_comm (k : Imaginary K) (A : E →L[ℝ] E) :
    K*enlarge K A = enlarge K A*K := by
  unfold enlarge
  rw [mul_add,add_mul,← mul_assoc K (K*A),← mul_assoc K K,k.square,
    mul_assoc (K*A),k.gram,neg_mul,one_mul,neg_mul,k.skew,mul_neg,
    neg_neg,mul_one,add_comm]

theorem enlarge_keep (j : Imaginary J) (anti : K*J = -(J*K)) (comm : K*A = A*K) :
    K*enlarge J A = enlarge J A*K := by
  unfold enlarge
  rw [mul_add,add_mul,comm,j.skew,mul_neg,mul_neg,neg_mul]
  congr 2
  rw [← mul_assoc K (J*A),← mul_assoc K J,anti,neg_mul,mul_assoc J K A,
    comm,neg_mul,← mul_assoc J A,mul_assoc (J*A),anti,mul_neg,neg_neg]
  simp only [mul_assoc]

theorem enlarge_both (jk : ScalarList J K) (A : E →L[ℝ] E) :
    J*enlarge J (enlarge K A) = enlarge J (enlarge K A)*J ∧
    K*enlarge J (enlarge K A) = enlarge J (enlarge K A)*K := by
  rcases jk with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · exact ⟨enlarge_comm j _,by simp⟩
  exact ⟨enlarge_comm j _,enlarge_keep j a (enlarge_comm k _)⟩

theorem enlarge_move (h : J = 0 ∨ Imaginary J) (m : J*op V = op V*J)
    (f : commError A V ≤ ε) :
    commError (enlarge J A) V ≤ ε+ε := by
  refine commError_add f ?_
  have p := (norm_nonneg _).trans f
  rcases h with rfl|j
  · simpa [commError] using p
  have u : commError J V ≤ 0 := by rw [commError,m,sub_self,norm_zero]
  have v : commError (adjoint J) V ≤ 0 := by rw [commError,j.skew,neg_mul,mul_neg,m,sub_self,norm_zero]
  have w := commError_mul (commError_mul u f j.norm (le_refl _)) v (le_refl _) (show ‖adjoint J‖ ≤ 1 by rw [adjoint.norm_map]; exact j.norm)
  simpa using w

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Keep the commutator estimate supplied by the cut, also for tests outside the original family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I D : Type} [Fintype D] {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {g θ ε τ : ℝ} {s : Finset I} {U : I → (E →L[ℝ] E)} {r : ℕ}

theorem Below.precise (q : Below S Q θ) (rank : finrank ℝ Q + r ≤ finrank ℝ E)
    (hard : Rigid s U r τ)
    (symm : S.toLinearMap.IsSymmetric)
    (moves : ∀ x ∈ s, ‖S * U x - U x * S‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ) :
    ∃ R : Submodule ℝ E, finrank ℝ R ≤ r ∧ Below S R (θ+(finrank ℝ E:ℝ)*g) ∧
      ∀ X : E →L[ℝ] E, ‖R.starProjection*X-X*R.starProjection‖ ≤
        (finrank ℝ E:ℝ)^2*(g⁻¹*‖S*X-X*S‖) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  have gap' := hard.cut d moves sep gp (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at gap' bound
  refine ⟨axis b u,?_,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  rw [axis_rank] at small ⊢
  · omega
  intro X
  have a := d.cut (X := X) sep gp le_rfl
  rwa [Fintype.card_fin] at a

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The capturing subspace may be chosen almost invariant at a controlled precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

theorem Charge.retain (a : Charge s U r j ε g δ S Q) (b : CaptureBudget s U r m τ ε g δ)
    (lt : j < m) (bad : ¬ Captures s U r ε δ Q) :
    ∃ T R, Charge s U r (j+1) ε g δ T R ∧ Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  unfold Captures at bad
  push Not at bad
  obtain ⟨V,rank,comm,x,hx,u,miss⟩ := bad
  have le : (j:ℝ) ≤ m := by exact_mod_cast lt.le
  have sm := a.quad x hx
  rw [u,one_pow,mul_one] at sm
  have small := sm.trans ((mul_le_mul_of_nonneg_right le
    (mul_nonneg (by positivity) b.sep.le)).trans b.small)
  have symm : (S+V.starProjection).toLinearMap.IsSymmetric := a.symm.add V.starProjection_isSymmetric
  have fm : Fixed s U (S+V.starProjection) ((↑(j+1:ℕ):ℝ)*ε) := by
    intro i hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact commError_add (a.comm i hi) (comm i hi)
  have q := a.quad.add_proj V
  have size : finrank ℝ (Q ⊔ V : Submodule ℝ E) ≤ 2*r := by
    have := finrank_sup_add_finrank_inf_eq Q V
    have := a.rank
    omega
  have k : (↑(j+1:ℕ):ℝ)*ε ≤ m*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m from lt)) b.nonneg
  obtain ⟨R,rk,lim,comm⟩ := q.precise (by have := b.room; omega) b.hard symm
    (fun i hi => (fm i hi).trans k) b.sep b.cost
  refine ⟨S+V.starProjection,R,⟨rk,?_,symm,?_,fm,?_⟩,fun i hi => (comm _).trans ?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact lim
  · intro y
    rw [add_apply,inner_add_left,proj_inner]
    exact add_nonneg (a.psd _) (sq_nonneg _)
  · intro A
    obtain ⟨B,e⟩ := energy_gain a.psd u b.positive miss.le small A
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (add_le_add le_rfl (a.bound B)) e

  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((fm i hi).trans k)
    (inv_nonneg.mpr b.sep.le)) (by positivity)

theorem CaptureBudget.stable (b : CaptureBudget s U r m τ ε g δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Captures s U r ε δ Q ∧
      Fixed s U Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  by_contra bad
  have build (j : ℕ) (lt : j ≤ m) : ∃ T R, Charge s U r j ε g δ T R ∧
      Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
    induction j with
    | zero =>
      refine ⟨_,_,zero_charge,fun i _ => ?_⟩
      have gp := b.sep
      have ep := b.nonneg
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      positivity
    | succ j ih =>
      obtain ⟨T,R,a,c⟩ := ih (by omega)
      exact a.retain b lt (fun h => bad ⟨R,a.rank,h,c⟩)
  obtain ⟨S,_,a,_⟩ := build m le_rfl
  exact b.large.not_ge ((a.bound 0).trans_eq (energy_zero S))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The scalar average is positive, has small range and controls the original projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

theorem enlarge_inner (J A : E →L[ℝ] E) (x y : E) :
    ⟪enlarge J A x,y⟫ = ⟪A x,y⟫ + ⟪A (adjoint J x),adjoint J y⟫ := by
  change ⟪A x + J (A (adjoint J x)),y⟫ = _
  rw [inner_add_left,adjoint_inner_right]

theorem enlarge_symm (J : E →L[ℝ] E) (h : A.toLinearMap.IsSymmetric) :
    (enlarge J A).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪enlarge J A x,y⟫ = ⟪x,enlarge J A y⟫
  rw [real_inner_comm _ x,enlarge_inner,enlarge_inner]
  refine congrArg₂ (· + ·) ?_ ?_ <;> exact (h _ _).trans (real_inner_comm _ _)

theorem enlarge_pos (J K : E →L[ℝ] E) (P : Submodule ℝ E) (x : E) :
    ‖P.starProjection x‖^2 ≤ ⟪enlarge J (enlarge K P.starProjection) x,x⟫ := by
  rw [enlarge_inner,enlarge_inner,enlarge_inner]
  simp only [proj_inner]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem enlarge_below (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    Below (enlarge J (enlarge K P.starProjection)) (forbidden J K P) 0 := by
  intro x hx
  rw [zero_mul]
  apply le_of_eq
  apply (mem_orthogonal _ _).mp hx
  change P.starProjection x + K (P.starProjection (adjoint K x)) +
    J (P.starProjection (adjoint J x) + K (P.starProjection (adjoint K (adjoint J x)))) ∈ _
  rw [map_add,add_add_add_comm]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (P.orthogonalProjectionOnto x).prop
      ⟨_,(P.orthogonalProjectionOnto (adjoint J x)).prop,rfl⟩)
    (Submodule.add_mem_sup ⟨_,(P.orthogonalProjectionOnto (adjoint K x)).prop,rfl⟩
      ⟨_,(P.orthogonalProjectionOnto (adjoint K (adjoint J x))).prop,rfl⟩)

theorem forbidden_eq (j : P.starProjection*J = J*P.starProjection)
    (k : P.starProjection*K = K*P.starProjection) : forbidden J K P = P := by
  have h (V : E →L[ℝ] E) (q : P.starProjection*V = V*P.starProjection) :
      P.map V.toLinearMap ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    apply starProjection_eq_self_iff.mp
    change (P.starProjection*V) x = V x
    rw [q,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx]
  have jk : P.starProjection*(J*K) = J*K*P.starProjection := by
    rw [← mul_assoc,j,mul_assoc,k,mul_assoc]
  exact le_antisymm (sup_le (sup_le le_rfl (h J j)) (sup_le (h K k) (h _ jk)))
    ((le_sup_left : P ≤ P ⊔ P.map J.toLinearMap).trans le_sup_left)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
