/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndFieldColumn
public import PowerGap.TightEndJetSeparation

/-! A record of the exceptional columns and the short list of coordinates required on each remaining column. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {r s : ℝ} {B : E →L[ℝ] E}

def columnSpace (J K : E →L[ℝ] E) (P : Submodule ℝ E) (i : Fin (finrank ℝ Pᗮ)) :=
  P ⊔ fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)

abbrev ColumnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → E) × ((i : Fin (finrank ℝ Pᗮ)) → columnSpace J K P i)

def columnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    ColumnRecord J K P :=
  (fun i => A ((stdOrthonormalBasis ℝ P) i),fun i =>
    (columnSpace J K P i).orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem record_difference (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    columnRecord J K P (A-B) = columnRecord J K P A - columnRecord J K P B := by
  apply Prod.ext
  · rfl
  funext i
  exact map_sub (columnSpace J K P i).orthogonalProjectionOnto _ _

theorem record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖columnRecord J K P (op U)‖ ≤ 1 := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (U.norm_map _).le.trans ((stdOrthonormalBasis ℝ P).orthonormal.norm_eq_one i).le
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply ((columnSpace J K P i).orthogonalProjectionOnto.le_opNorm
    (U ((stdOrthonormalBasis ℝ Pᗮ) i))).trans
  rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ Pᗮ).orthonormal.norm_eq_one,mul_one]
  exact (columnSpace J K P i).orthogonalProjectionOnto_norm_le

theorem column_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (ColumnRecord J K P) ≤ (2*finrank ℝ P + 4)*finrank ℝ E := by
  have a (i) : finrank ℝ (columnSpace J K P i) ≤ finrank ℝ P+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add le_rfl (line_rank_le _ _ _))
  unfold ColumnRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  apply (Nat.add_le_add le_rfl (sum_le_sum fun i _ => a i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have d : finrank ℝ Pᗮ ≤ finrank ℝ E := Pᗮ.finrank_le
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ d)).trans
  exact le_of_eq (by ring)

theorem column_image {w : E} (h : w ∈ P) (p : 0 ≤ r)
    (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ r) :
    ‖A w‖ ≤ dR P * r * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ P
  let v : P := ⟨w,h⟩
  have m (i) : ‖⟪b i,v⟫ • A (b i)‖ ≤ r*‖w‖ := by
    rw [norm_smul,mul_comm]
    apply mul_le_mul (c i) _ (norm_nonneg _) p
    exact (norm_inner_le_norm (𝕜 := ℝ) (b i) v).trans_eq (by
      rw [b.orthonormal.norm_eq_one,one_mul]; rfl)
  have e : (∑ i, ⟪b i,v⟫ • A (b i)) = A w := by
    have t := congrArg (A.comp P.subtypeL) (b.sum_repr' v)
    simp only [map_sum,map_smul] at t
    exact t
  rw [← e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => m i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Recover the operator norm from the exceptional columns and the short records, using the off-diagonal estimate for all other coordinates. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {r s : ℝ} {B : E →L[ℝ] E}

theorem column_op_norm (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q A r)
    (d : ‖columnRecord J K (forbidden J K Q) A‖ ≤ s) : ‖A‖ ≤ dR E * (s+r) := by
  let P := forbidden J K Q
  have b : 0 ≤ s := (norm_nonneg _).trans d
  have v := add_nonneg b p
  have left (i) : ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ s+r :=
    (pi_norm_le_iff_of_nonneg b |>.mp ((norm_fst_le _).trans d) i).trans (le_add_of_nonneg_right p)
  have right (i) : ‖A ((stdOrthonormalBasis ℝ Pᗮ) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ Pᗮ
    have m := (pi_norm_le_iff_of_nonneg b).mp ((norm_snd_le _).trans d) i
    exact (h.column p a (e i).prop (e.orthonormal.norm_eq_one i)).trans (add_le_add m le_rfl)
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) v)
  intro z
  have f (S : Submodule ℝ E)
      (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ S) i)‖ ≤ s+r) :
      ‖A (S.starProjection z)‖ ≤ dR S * (s+r) * ‖z‖ := by
    refine (column_image (S.starProjection_apply_mem z) v c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dR_nonneg _) v))
    exact (S.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) S.starProjection_norm_le)
  have k := (norm_add_le _ _).trans (add_le_add (f P left) (f Pᗮ right))
  rw [← map_add,starProjection_add_starProjection_orthogonal,← add_mul,← add_mul,
    dR,dR,← Nat.cast_add,finrank_add_finrank_orthogonal] at k
  exact k

theorem column_separate (a : ScalarList J K) (p : 0 ≤ r)
    (small : 4*dR E*r ≤ 1) (h : OnPairs J K Q (A-B) (2*r*‖A-B‖))
    (large : 4*dR E*s < ‖A-B‖) :
    s+s ≤ ‖columnRecord J K (forbidden J K Q) A - columnRecord J K (forbidden J K Q) B‖ := by
  rw [← record_difference]
  by_contra! e
  have b := column_op_norm a (by positivity) h e.le
  linarith only [b,large,mul_le_mul_of_nonneg_right small (norm_nonneg (A-B))]

theorem count_local (a : ScalarList J K) {F : Finset (Rot E)} {l : ℕ}
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (e : 0 < s) (fit : 1+s ≤ 2^l*s)
    (near : ∀ U ∈ F, ‖offset U‖ ≤ r)
    (large : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 4*dR E*s < ‖op U - op V‖)
    (pair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
      OnPairs J K Q (offset (U⁻¹*V)) (r*‖offset (U⁻¹*V)‖)) :
    F.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E)) := by
  let P := forbidden J K Q
  let f := fun U : Rot E => columnRecord J K P (op U)
  have recs (V) (v : V ∈ F) (U) (u : U ∈ F) (ne : V ≠ U) :
      s+s ≤ ‖f V - f U‖ :=
    column_separate a p small ((pair U u V v ne.symm).unbase (near U u)) (large V v U u ne)
  refine (ball_count F f e fit (fun U _ => record_small _ _ _ U) recs).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul_left _ ((column_rank J K P).trans (Nat.mul_le_mul_right _ ?_))
  have v : finrank ℝ P ≤ 4*finrank ℝ Q := forbidden_rank J K Q
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An operator-norm tube around a subspace gives a mean-square bound for the normalized vectors of the conjugated displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

def asTensor : (E →L[ℝ] E) →ₗ[ℝ] E ⊗[ℝ] E where
  toFun := vec
  map_add' x y := mat_injective (by rw [mat_vec,map_add,mat_vec,mat_vec])
  map_smul' c x := mat_injective (by simp only [mat_vec,map_smul,RingHom.id_apply])

theorem span_residual (h : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ B - D‖ ≤ ε) :
    ∃ T : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ T ≤ finrank ℝ H ∧
      residualAd law T (frame B) ≤ ε^2 := by
  let T := H.map asTensor
  refine ⟨T,finrank_map_le _ _,?_⟩
  refine le_trans ?_ (law.mean_const (ε^2)).le
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  obtain ⟨D,d,m⟩ := h _ hi
  have u : frame D ∈ T := T.smul_mem _ (show vec D ∈ T from ⟨D,d,rfl⟩)
  have v : Tᗮ.starProjection (frame D) = 0 := by
    rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
    exact u
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [ad_frame,← sub_zero (Tᗮ.starProjection _),← v,← map_sub,← frame_sub]
  exact (Tᗮ.norm_starProjection_apply_le _).trans ((frame_small _).trans m)

omit [FiniteDimensional ℝ E] in
theorem act_displacement (V U : Rot E) :
    act V (offset U) = offset (V*U*V⁻¹) := by
  rw [act,offset,offset,map_mul op,map_mul op,mul_sub,mul_one,sub_mul,
    ← map_mul op (V) (V⁻¹),mul_inv_cancel,map_one]

omit [FiniteDimensional ℝ E] in
theorem act_invariant_norm (V : Rot E) (A : E →L[ℝ] E) : ‖act V A‖ = ‖A‖ := by
  have h := act_isometry V A 0
  simpa [act] using h

omit [FiniteDimensional ℝ E] in
theorem rescale_tube (p : 0 < ‖A‖) (v : ∃ D ∈ H, ‖act V A-D‖ ≤ ε*‖A‖) :
    ∃ D ∈ H, ‖act V (‖A‖⁻¹ • A) - D‖ ≤ ε := by
  obtain ⟨D,d,m⟩ := v
  refine ⟨_,H.smul_mem ‖A‖⁻¹ d,?_⟩
  rw [act,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p,mul_comm]
  exact m

variable {x y : E} [Nontrivial E]

theorem entry_scale (p : 0 < ‖A‖) (u : 0 ≤ r)
    (h : ⟪mat (frame (‖A‖⁻¹ • A)) x,y⟫^2 ≤ r^2) :
    |⟪A x,y⟫| ≤ (√(dR E)*r)*‖A‖ := by
  have a := le_of_sq_le_sq ((sq_abs _).le.trans h) u
  rw [frame,map_smul,mat_vec,smul_apply,smul_apply,real_inner_smul_left,
    real_inner_smul_left,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (sqrt_pos_of_pos dR_pos)),
    abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ (sqrt_pos_of_pos dR_pos),
    inv_mul_le_iff₀ p,mul_comm ‖A‖] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A short law of degree four and a packing bound for powers force tiny displacements to have only small coefficients between orthogonal field lines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

theorem residual_uniform (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (err : dR E^8 * (tower t 493810)⁻¹ ≤ ε^2)
    (p : ‖X‖ ≤ 1) (base : residualAd law T X ≤ ε^2)
    (V : Rot E) (v : Admissible Q J K V) :
    residualAd law T (adRot V X) ≤ ε^2+ε^2 := by
  have a : dR Tᗮ ≤ dR E^2 := by
    have w := Tᗮ.finrank_le
    rw [finrank_tensorProduct] at w
    unfold dR
    rw [sq]
    exact_mod_cast w
  refine (residual_rotate d ord p v T).trans (add_le_add base (le_trans ?_ err))
  rw [show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
    (inv_nonneg.mpr (tower_pos _ _).le)

variable [Nontrivial E]

theorem small_displacement (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 493810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (norm : 0 < ‖A‖)
    (rank : finrank ℝ H < k)
    (tube : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ A - D‖ ≤ ε*‖A‖) :
    OnPairs J K Q A (r*‖A‖) := by
  obtain ⟨T,w,b⟩ := span_residual (law := law) (H := H) (B := ‖A‖⁻¹ • A)
    (ε := ε) fun z hz => rescale_tube norm (tube z hz)
  have y := frame_small (‖A‖⁻¹ • A)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr norm.le),inv_mul_cancel₀ norm.ne'] at y
  intro x z a
  have l := a.small_cross units dim (by omega : 2 * finrank ℝ T < n^2)
    (residual_uniform d ord err y b)
  exact (entry_scale norm (show 0 ≤ 2*ε by positivity) (l.trans_eq (by ring))).trans
    (mul_le_mul_of_nonneg_right cost norm.le)

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

def SmallPacking (P : Finset (Rot E)) (k m : ℕ) (δ : ℝ) :=
  ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U-op V‖) → D.card < m^k

theorem local_rigidity (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 493810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (one : 1 ∈ P) (cap : SmallPacking P k m δ) (dn : 0 ≤ δ)
    (word : ∀ z ∈ law.atoms, z.2⁻¹ * U * (z.2⁻¹)⁻¹ ∈ P)
    (norm : 0 < ‖offset U‖)
    (room : δ+2*((k*m:ℕ)*‖offset U‖)^2 ≤ ε*‖offset U‖) :
    OnPairs J K Q (offset U) (r*‖offset U‖) := by
  obtain ⟨H,b,h⟩ := tiny_span one dn cap norm.le room
  refine small_displacement d ord units dim fee err p cost norm b ?_
  intro z hz
  rw [act_displacement]
  exact h _ (word z hz) (by rw [← act_displacement,act_invariant_norm])

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Refine a coarser net once at the lower dimension. The bound works even if the original separation already exceeds the coarse radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

theorem cell_refine (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r)
    (u : ∀ X ∈ a, separation X U ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    a.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply count_local units p small sn fit
  · intro Z z
    obtain ⟨V,v,rfl⟩ := mem_image.mp z
    rw [show f V=U⁻¹*V from rfl,relative_norm]
    exact (op_le_separation V U).trans ((mul_le_mul_of_nonneg_left
      (u _ v) (sqrt_nonneg _)).trans radius)
  · intro X x Y y ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    refine low.trans_lt (lt_of_lt_of_le ?_ (separation_le _ _))
    unfold f
    rw [separation_left]
    exact ap V v W w (fun e => ne (congrArg f e))
  intro X x Y y ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp x
  obtain ⟨W,w,rfl⟩ := mem_image.mp y
  have h : (f V)⁻¹*f W = V⁻¹*W := by unfold f; group
  rw [h]
  apply pair _ v _ w (fun e => ne (congrArg f e))
  rw [two_mul]
  exact (separation_tri V U W).trans (add_le_add (u _ v)
    ((separation_symm _ _).le.trans (u _ w)))

theorem thin_net (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r) (cp : 0 ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    ∃ b ⊆ a, Apart b (max δ c) ∧
      a.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a cp
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun U u V v ne => max_lt (ap U (n.subset u) V (n.subset v) ne)
    (n.apart U u V v ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ u).1) _ ?_
  intro X _
  apply cell_refine (U := X) units (ap.restrict (filter_subset _ _)) sn fit low p small radius
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  intro Y y Z z
  exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Word lengths for a telescoping argument. The dependence on the design parameter q is linear even at the final step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q i j h k n N l : ℕ}

def orbitLength (t q j : ℕ) := 2^(5*j+t^20200)*(q+1)

theorem orbit_succ (t q j : ℕ) :
    orbitLength t q (j+1) = 32*orbitLength t q j := by
  unfold orbitLength
  rw [show 5*(j+1)+t^20200 = 5+(5*j+t^20200) by omega,pow_add, mul_assoc]
  rfl

theorem orbit_floor (t q j : ℕ) : 2^(t^20200)*(q+1) ≤ orbitLength t q j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem orbit_poly (big : 6000001 ≤ t) (q j : ℕ) (k : ℕ) (p : k ≤ 6000001^2) :
    t^k*(q+1) ≤ orbitLength t q j := by
  have room := p.trans (Nat.pow_le_pow_left big 2)
  refine (Nat.mul_le_mul_right _ ?_).trans (orbit_floor t q j)
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
    ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))

theorem orbit_upper (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^493650) :
    orbitLength t q j ≤ 2^(t^493810)*(q+1) := by
  have p : 0 < t := by omega
  have u : 5*j ≤ t^493651 := by
    rw [pow_succ' t 493650]
    exact Nat.mul_le_mul (by omega) step
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.add_le_add_right u _).trans (power_add (by omega) (by decide) (by decide))

theorem orbit_limit (big : 6000001 ≤ t) (len : q ≤ 2^(t^2094963)) (step : j ≤ t^493650) :
    2*orbitLength t q j ≤ 2^(t^2094975) := by
  have p : 1 ≤ (2:ℕ)^(t^2094963) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^2094963) := by omega
  refine (Nat.mul_le_mul_left 2 (orbit_upper big q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 493810 < 2094964)
    (by decide : 2094963 < 2094964)
  have f : t^2094964 + 2 ≤ t^2094975 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 2094964 < 2094975) (by decide : 1 < 2094975)
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Between two consecutive resolutions insert a third scale, leaving room both to count conjugators and to assign translated words injectively to the final net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q i j h k n N l : ℕ}

def dyadic (t k : ℕ) := ((tower t 4)^k)⁻¹

def resolution (t j : ℕ) := dyadic t (2*j+1)

def intermediate (t j : ℕ) := dyadic t (2*j+2)

theorem dyadic_pos (t k : ℕ) : 0 < dyadic t k := inv_pos.mpr (pow_pos (tower_pos _ _) _)

theorem dyadic_small (t k : ℕ) : dyadic t k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (tower_one _ _))

theorem dyadic_step (t k : ℕ) : tower t 4 * dyadic t (k+1) = dyadic t k := by
  rw [dyadic,dyadic,pow_succ',mul_inv,← mul_assoc,mul_inv_cancel₀ (tower_pos _ _).ne',one_mul]

theorem inter_step (t j : ℕ) :
    tower t 4 * intermediate t j = resolution t j := dyadic_step _ _

theorem resolution_step (t j : ℕ) :
    tower t 4 * resolution t (j+1) = intermediate t j := by
  rw [resolution,intermediate,show 2*(j+1)+1=2*j+2+1 by omega,dyadic_step]

theorem dyadic_fits (big : 6000001 ≤ t) (k : ℕ) (i : ℕ)
    (cap : k ≤ 10000000) (v : i ≤ 80000) :
    i*power t k ≤ tower t 4 := by
  have h : (i:ℝ) ≤ tower t 3 := (show (i:ℝ) ≤ 80000 by
    exact_mod_cast v).trans (tower_big big _ (by decide))
  exact (mul_le_mul h (polynomial_le_tower big cap 3 (by decide))
    (power_pos big _).le (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem inter_room (big : 6000001 ≤ t) (j d : ℕ) :
    8*(power t (powerLength t d)*intermediate t j) ≤ resolution t j := by
  have := powerLength_hi t d
  rw [← mul_assoc,← inter_step]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big (powerLength t d) 8 (by omega) (by decide))
      (dyadic_pos _ _).le

theorem last_room (big : 6000001 ≤ t) (j : ℕ) :
    2*resolution t (j+1) ≤ intermediate t j := by
  rw [← resolution_step]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big big _ (by decide))) (dyadic_pos _ _).le

theorem resolution_floor (big : 6000001 ≤ t) (a : j ≤ t^493650) :
    (tower t 493660)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^493650 := Nat.one_le_pow _ _ (by omega)
  have k : 2*j+1 ≤ t^493651 := by
    rw [pow_succ' t 493650]
    exact le_trans (by omega : 2*j+1 ≤ 3*t^493650) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem orbit_fit (big : 6000001 ≤ t) (a : j ≤ t^493650) :
    1+resolution t j/8 ≤ 2^(t^493670)*(resolution t j/8) := by
  have m : 9*tower t 493660 ≤ tower t 493670 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 493660 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 493670 * resolution t j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (resolution_floor big a) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : resolution t j ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The counting scale remains coarser than the original cover, even with a zero design length parameter. The additive one is paid for by the scalar track bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q i j h k n N l : ℕ}

theorem track_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h ≤ (tower t 493925)⁻¹ := by
  have b := tower_big big 494035 (by decide)
  have a := (stepError_hold (le_trans (by norm_num) b) (block_δ big i).le
    (block_limit big i) st).2
  have g := ((stageCount_range big hi).2.trans_lt (by norm_num : (1:ℝ)/80000 < 1))
  change 20*tower t 494035^6*blockTrack t i h ≤ _ at a
  have m : tower t 493925 ≤ 20*tower t 494035^6 := by
    refine (tower_mono big (by decide : 493925 ≤ 494035)).trans ?_
    have k := le_self_pow₀ (tower_one t 494035) (by decide : (6:ℕ) ≠ 0)
    exact k.trans (le_mul_of_one_le_left (pow_nonneg (tower_pos _ _).le _) (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_comm]
  exact (mul_le_mul_of_nonneg_right m (track_positive big _ _).le).trans (a.trans g.le)

theorem length_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 493925)⁻¹) (step : j ≤ t^493650) :
    orbitLength t q j * blockTrack t i h ≤ tower t 493810 * (2*(tower t 493925)⁻¹) := by
  have a : (↑(orbitLength t q j):ℝ) ≤ tower t 493810*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast orbit_upper big q step
  refine (mul_le_mul_of_nonneg_right a (track_positive big _ _).le).trans ?_
  rw [mul_assoc,add_mul,one_mul,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le

theorem small_margin {x y : ℝ} (p : 80000 ≤ x) (b : x^3 ≤ y) :
    16*(x*(2*y⁻¹)) + 2*y⁻¹ ≤ x⁻¹ := by
  have a : 0 < x := by linarith
  have c := (pow_pos a 3).trans_le b
  rw [← mul_assoc x,← mul_assoc (16:ℝ),← add_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ c a,one_mul]
  refine le_trans ?_ b
  nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg x),mul_le_mul_of_nonneg_right p a.le,a]

theorem width_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 493925)⁻¹) (step : j ≤ t^493650) :
    adjustedWidth t i h (orbitLength t q j) ≤ resolution t j := by
  have r : tower t 493925 ≤ ((↑(2^(t^2094975):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 493925 ≤ 2094975)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 493660 ≤ 493810))).trans (resolution_floor big step))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Telescope exactly t^493650 steps. The endpoint bound equals the product of the allowable factors, so a strict excess at every step is impossible. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

theorem telescope_card {f : ℕ → ℕ} {N A : ℕ} (p : 0 < N) (start : 1 ≤ f 0)
    (stop : f N ≤ 2^(A*N)) : ∃ j < N, f (j+1) ≤ 2^A*f j := by
  by_contra! h
  have g (i : ℕ) (l : i ≤ N) : 2^(A*i) ≤ f i ∧ (0 < i → 2^(A*i) < f i) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have b := (Nat.mul_le_mul_left (2^A) (ih (by omega)).1).trans_lt (h i l)
      rw [Nat.mul_succ,Nat.add_comm,pow_add]
      exact ⟨b.le,fun _ => b⟩
  exact (g N le_rfl).2 p |>.not_ge stop

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Elementary sizes for the displacement argument. The number of digits times the logarithm of their range exceeds the original packing cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

def digitRank (t e : ℕ) : ℕ := t^(2*e-10)
def digitBase (t e : ℕ) : ℕ := 2^(t^((5095000-2*e)+21))

theorem digit_overflow (big : 6000001 ≤ t) (u : 2094995 ≤ e) (v : e ≤ 3000001) :
    2^(t^5095004) < digitBase t e ^ digitRank t e := by
  rw [digitBase,digitRank,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

theorem radix_product (big : 6000001 ≤ t) {a b c : ℕ} (p : a < c) (q : b < c) :
    tower t a * tower t b ≤ tower t c := by
  unfold tower
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (power_add (by omega) p q)

theorem digit_count (big : 6000001 ≤ t) (v : e ≤ 3000001) :
    (↑(digitRank t e * digitBase t e):ℝ) ≤ tower t ((5095000-2*e)+22) := by
  rw [digitRank,digitBase,Nat.cast_mul,Nat.cast_pow (2:ℕ),Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (polynomial_le_tower big (by omega) 3 (by decide))
    (by positivity)).trans (radix_product big (by omega) (by omega : ((5095000-2*e)+21) < ((5095000-2*e)+22)))

theorem digit_dimensions (big : 6000001 ≤ t) {d k : ℕ}
    (scale : BlockScale t d e) (rk : k ≤ t^(splitSize t d)) :
    4*k+8+8*t^(e-2) ≤ d ∧ 2*digitRank t e ≤ (t^(e-2))^2 := by
  have tp : 0 < t := by omega
  have a := scale.lo
  have b := scale.remaining
  have z : 1 ≤ t^(e-2) := one_le_pow₀ (by omega)
  have m := rk.trans (Nat.pow_le_pow_right tp (by omega : (splitSize t d) ≤ (e-2)))
  constructor
  · refine le_trans (by omega : 4*k+8+8*t^(e-2) ≤ 20*t^(e-2)) ?_
    refine (Nat.mul_le_mul_right _ (by omega : 20 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans scale.lower
  rw [← pow_mul,digitRank]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp (by omega)

theorem digit_precision (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    d^8 * (tower t 493810)⁻¹ ≤ ((tower t 5)⁻¹)^2 := by
  have v : d ≤ tower t 4 := dim.trans (polynomial_le_tower big (by decide) 4 (by decide))
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul (pow_le_pow_left₀ p v 8) le_rfl (pow_nonneg (tower_pos _ _).le _) (pow_nonneg (tower_pos _ _).le _)).trans
    ((mul_le_mul (tower_raise big (by decide : 4 < 6) (by omega))
      (tower_raise big (by decide : 5 < 6) (by omega)) (pow_nonneg (tower_pos _ _).le _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! All the first-order remainders together and the final separation tolerance cost at most the allowed fraction of a displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

theorem tower_fraction (big : 6000001 ≤ t) {a b c : ℕ} (ha : a < c) (hb : b < c)
    (u : x ≤ tower t a) :
    x * (tower t c)⁻¹ ≤ (tower t b)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans (radix_product big ha hb)

theorem digit_room (big : 6000001 ≤ t) (v : e ≤ 3000001)
    (lo : (tower t 493660)⁻¹ ≤ x) (hi : x ≤ (tower t ((5095000-2*e)+27))⁻¹) :
    (tower t 493910)⁻¹ + 2*((digitRank t e*digitBase t e:ℕ)*x)^2 ≤ (tower t 5)⁻¹*x := by
  have a : 2 * (tower t 493910)⁻¹ ≤ (tower t 5)⁻¹*x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr (tower_pos t 5).le))
    rw [← div_eq_mul_inv,← mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _)
      (mul_pos (tower_pos _ _) (tower_pos _ _)),one_mul]
    exact (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 493661 (by decide)))
      (radix_product big (by decide : 5 < 493661) (by decide))
      (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))
  have ax : 4 * (↑(digitRank t e*digitBase t e):ℝ)^2 ≤ tower t ((5095000-2*e)+25) :=
    (mul_le_mul ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big ((5095000-2*e)+23) (by omega)))
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (digit_count big v) 2).trans
        (tower_raise big (by omega : ((5095000-2*e)+22) < ((5095000-2*e)+23)) (by omega)))
      (sq_nonneg _) (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))
  have p := ((inv_pos.mpr (tower_pos _ _)).trans_le lo).le
  have b : (4*(↑(digitRank t e*digitBase t e):ℝ)^2)*x ≤ (tower t 5)⁻¹ :=
    (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (tower_fraction big (by omega) (by omega) ax)
  linarith only [a,mul_le_mul_of_nonneg_right b p]

theorem dimension_small (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    4*d ≤ tower t 4 ∧ 2*√d ≤ tower t 4 := by
  have q : 4*power t 3000001 ≤ tower t 4 := by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 3000001 4 (by decide) (by decide)
  have z : √d ≤ power t 3000001 := by
    exact (sqrt_le_iff.mpr ⟨(power_pos big _).le,
      dim.trans (le_self_pow₀ (power_one big _) (by decide))⟩)
  constructor <;> linarith only [p,dim,q,z]

theorem digit_relative (big : 6000001 ≤ t) (_v : e ≤ 3000001) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    4*d*(tower t 4)⁻¹ ≤ 1 ∧
    √d*(2*(tower t 5)⁻¹) ≤ (tower t 4)⁻¹ ∧
    √d*(tower t ((5095000-2*e)+30))⁻¹ ≤ (tower t 4)⁻¹ ∧
    √d*(2*(tower t ((5095000-2*e)+30))⁻¹) ≤ (tower t ((5095000-2*e)+27))⁻¹ := by
  obtain ⟨a,b⟩ := dimension_small big p dim
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul,
    ← mul_assoc (√d) 2,← mul_assoc (√d) 2,mul_comm (√d) 2]
  refine ⟨a,tower_fraction big (by decide) (by decide) b,?_,
    tower_fraction big (by omega) (by omega) b⟩
  exact tower_fraction big (by omega : 4 < ((5095000-2*e)+30)) (by omega) (by linarith [sqrt_nonneg d])

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
