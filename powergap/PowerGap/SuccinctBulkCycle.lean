/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.SuccinctAngleSeparation
public import PowerGap.SuccinctCircleDeficit
public import PowerGap.SuccinctCountingBlock
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctScreenRow
public import PowerGap.SuccinctShieldedRule
public import PowerGap.SuccinctSymmetricDegree

/-! An orthogonal map commuting with a complex structure gives a list of unit phases realizing every normalized moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

abbrev Axis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

abbrev Labels (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Axis E × Bool

theorem labels_card (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Fintype.card (Labels E) = finrank ℝ E * 2 := by simp [Labels,Axis]

structure Phases (J : E →L[ℝ] E) (V : Rot E) (z : Labels E → ℂ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  power : ∀ k : ℕ, ∑ i, (z i)^k = Fintype.card (Labels E) * rotTrace J (V^k)

variable [Nontrivial E]

theorem tau_axes (d : OrthonormalBasis (Axis E) ℝ E) (X : E →L[ℝ] E) :
    (finrank ℝ E : ℝ) * tau X = ∑ i, ⟪X (d i),d i⟫ := by
  rw [tau_eq,realTr_basis d]
  exact mul_inv_cancel_left₀ dR_pos.ne' _

theorem rot_axes (d : OrthonormalBasis (Axis E) ℝ E) (V : Rot E) (J : E →L[ℝ] E) :
    Fintype.card (Labels E) * rotTrace J V =
      ∑ i, (2:ℂ)*⟨⟪op V (d i),d i⟫,⟪op V (d i),J (d i)⟫⟩ := by
  rw [labels_card,rotTrace,ctau,← mul_sum,Nat.cast_mul,mul_comm (finrank ℝ E : ℂ),
    mul_assoc,Nat.cast_ofNat]
  congr 1
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero,tau_axes d]
  simp only [Complex.im_sum,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    add_zero,tau_axes d,mul_apply_eq_comp,adjoint_inner_left]

theorem imaginary_list (s : ScalarList J K) (a : Commute J (op V)) (nj : J ≠ 0) :
    ∃ z, Phases J V z := by
  have j := (scalar_cases s).1.resolve_left nj
  obtain ⟨d,w,g⟩ := phase_axes j a
  refine ⟨fun b => w b.1,fun b => complex_unit j (d.orthonormal.1 b.1) (g _),?_⟩
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  refine sum_congr rfl ?_
  intro i _
  rw [complex_power s nj a (g i) k,first_axis j (d.orthonormal.1 i),
    second_axis j (d.orthonormal.1 i)]
  simp [two_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Without a complex structure each cosine is represented by a conjugate pair. No choice of eigenvalue labels is required to vary continuously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

def phase (x : ℝ) : ℂ := ⟨x,Real.sqrt (1-x^2)⟩

theorem phase_unit {x : ℝ} (h : |x| ≤ 1) : ‖phase x‖ = 1 := by
  have e : (phase x).re^2 + (phase x).im^2 = 1 := by
    change x^2 + Real.sqrt (1-x^2)^2 = 1
    rw [Real.sq_sqrt (by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2])]
    ring
  have a : ‖phase x‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq,e]
  nlinarith only [a,norm_nonneg (phase x)]

theorem add_bar (z : ℂ) : z + conj z = 2 * (z.re:ℂ) := by
  apply Complex.ext <;> simp
  ring

theorem power_re (u : ‖z‖ = 1) (k : ℕ) : (z^k).re = turnCos k z.re := by
  induction k using Nat.twoStepInduction with
  | zero => simp [turnCos]
  | one => simp [turnCos]
  | more k a b =>
    have g : z^(k+2) = 2 * (z.re:ℂ)*z^(k+1) - z^k := by
      rw [← add_bar,add_mul,← pow_succ',pow_succ' z k,← mul_assoc (conj z),
        mul_comm (conj z),self u,one_mul,add_sub_cancel_right]
    rw [g,turnCos,Complex.sub_re,Complex.mul_re]
    simp [a,b]

theorem cos_inner (V : Rot E) (x : E) : ⟪cosOp V x,x⟫ = ⟪op V x,x⟫ := by
  rw [cosOp,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    show op V⁻¹ = adjoint (op V) from (counit V).symm,adjoint_inner_left,
    real_inner_comm (op V x)]
  ring

variable [Nontrivial E]

theorem real_list (V : Rot E) : ∃ z, Phases 0 V z := by
  obtain ⟨d,r,h⟩ := exists_diagonal (cosOp_symm V)
  let w := fun i => phase (r i)
  have u (i) : ‖w i‖ = 1 := phase_unit (cosOp_unit h i)
  refine ⟨fun b => if b.2 then w b.1 else conj (w b.1),?_,?_⟩
  · intro b
    split_ifs <;> simp [u]
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  apply sum_congr rfl
  intro i _
  have e : ⟪op (V^k) (d i),d i⟫ = turnCos k (w i).re := by
    rw [← cos_inner,cosOp_eval h,real_inner_smul_left,real_inner_self_eq_norm_sq,
      d.orthonormal.1 i,one_pow,mul_one]
    rfl
  rw [e,← power_re (u i)]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    ← map_pow,add_bar,zero_apply,inner_zero_right]
  rfl

theorem phase_list (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ z, Phases J V z := by
  by_cases nj : J = 0
  · subst J; exact real_list _
  exact imaginary_list s a nj

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! In the cosine eigenbasis, double each eigenvalue to the conjugate pair of phases and compute the column overlaps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum

def doubled (V : Rot E) (p : Labels E) : ℂ :=
  let z := phase (angleValues V p.1)
  if p.2 then z else conj z

theorem doubled_unit (V : Rot E) (p : Labels E) : ‖doubled V p‖ = 1 := by
  simp only [doubled]
  split_ifs <;> simp [phase_unit (angleValues_unit _ _)]

theorem doubled_power (V : Rot E) (k : ℕ) :
    ∑ p, (doubled V p)^k = (2:ℂ)*(realTr (op (V^k)):ℂ) := by
  rw [Fintype.sum_prod_type,realTr_basis (angleBasis V),Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have v := phase_unit (angleValues_unit V i)
  rw [← cos_inner,cosOp_eval (angle_diag V),real_inner_smul_left,real_inner_self_eq_norm_sq,
    (angleBasis V).orthonormal.1 i,one_pow,mul_one]
  simp only [doubled,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,← map_pow,add_bar,
    power_re v]
  rfl

theorem doubled_overlap (V : Rot E) (j k : ℕ) :
    ‖∑ p, (doubled V p)^j * conj ((doubled V p)^k)‖^2 = 4 * adCorrelation V j k := by
  have up (a b : ℕ) (h : a ≤ b) :
      ‖∑ p, (doubled V p)^a * conj ((doubled V p)^b)‖^2 = 4 * adCorrelation V a b := by
    have e (p) : (doubled V p)^a * conj ((doubled V p)^b) = conj ((doubled V p)^(b-a)) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
      rw [map_mul,← mul_assoc,self (by rw [norm_pow,doubled_unit,one_pow]),one_mul]
    have q : (V^a)⁻¹*V^b = V^(b-a) := by
      rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le h]
    simp_rw [e]
    rw [← map_sum,doubled_power,Complex.norm_conj,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,adCorrelation,q]
    norm_num
  rcases le_total j k with h|h
  · exact up _ _ h
  rw [← Complex.norm_conj,map_sum,ad_flip]
  simp only [map_mul,starRingEnd_self_apply]
  simpa only [mul_comm] using up k j h

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Nearby cosines give nearby phases on the upper semicircle, including at the endpoints. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum
variable {s t w : ℝ}

theorem root_delta (a : 0 ≤ s) (b : 0 ≤ t) :
    (√s-√t)^2 ≤ |s-t| := by
  rcases le_total s t with q|q
  · rw [abs_of_nonpos (sub_nonpos.mpr q)]
    nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (Real.sqrt_nonneg s)]
  rw [abs_of_nonneg (sub_nonneg.mpr q)]
  nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (Real.sqrt_nonneg t)]

theorem phase_distance (a : |s| ≤ 1) (b : |t| ≤ 1) :
    ‖phase s - phase t‖^2 ≤ 4*|s-t| := by
  have asq : s^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) a 2
  have bsq : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) b 2
  have r := root_delta (sub_nonneg.mpr asq) (sub_nonneg.mpr bsq)
  rw [sub_sub_sub_cancel_left,sq_sub_sq t s] at r
  have h : |t+s| ≤ 2 := (abs_add_le _ _).trans ((add_le_add b a).trans_eq (by norm_num))
  have f : |s-t| ≤ 2 := (abs_sub _ _).trans ((add_le_add a b).trans_eq (by norm_num))
  rw [abs_mul,abs_sub_comm t s] at r
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  change (s-t)*(s-t) + (√(1-s^2)-√(1-t^2))*(√(1-s^2)-√(1-t^2)) ≤ _
  nlinarith only [r,sq_abs (s-t),mul_le_mul_of_nonneg_right f (abs_nonneg (s-t)),
    mul_le_mul_of_nonneg_right h (abs_nonneg (s-t))]

theorem phase_close (a : |s| ≤ 1) (b : |t| ≤ 1)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (near : |s-t| ≤ w) :
    (k:ℝ)*‖phase s-phase t‖ ≤ 1/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left ((phase_distance a b).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))) (sq_nonneg (k:ℝ)),cost]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Evaluation of the full overlap sum and the contribution of close pairs of cosine eigenvalues. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum
variable {w : ℝ}

def overlapCost (V : Rot E) (k : ℕ) (i j : Labels E) :=
  ‖∑ h ∈ range k, (doubled V i)^h * conj ((doubled V j)^h)‖^2

theorem overlap_total (V : Rot E) (k : ℕ) :
    ∑ i, ∑ j, overlapCost V k i j =
      4 * ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation V i j := by
  change gramMass univ (range k) (fun i j => doubled V i ^ j) = _
  rw [gramSwap]
  simp only [gramMass,doubled_overlap,mul_sum]

theorem overlap_large (V : Rot E) (k : ℕ) (i j : Axis E)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (near : |angleValues V i-angleValues V j| ≤ w) :
    ((k:ℝ)/2)^2 ≤ overlapCost V k (i,true) (j,true) := by
  have a := phase_unit (angleValues_unit V i)
  have b := phase_unit (angleValues_unit V j)
  have h := phase_close (angleValues_unit V i) (angleValues_unit V j) cost near
  rw [← shift b] at h
  have z := sum_lower (unit_mul a b) h
  simp only [overlapCost,doubled,ite_true,map_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) z 2

omit [FiniteDimensional ℝ E] in
theorem overlap_rows (A : Finset (Axis E)) (f : Labels E → ℝ)
    (b : ∀ i, 0 ≤ f i) : ∑ i ∈ A, f (i,true) ≤ ∑ i, f i := by
  let u := fun i : Axis E => (i,true)
  have inj : Set.InjOn u A := fun _ _ _ _ e => congrArg Prod.fst e
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (A.image u))
    (fun i _ _ => b i)
  rwa [sum_image inj] at h

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Unnormalized traces change by at most the codimension plus the rank times the operator error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

theorem trace_compression (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    realTr (A*P.starProjection) = realTr (compress P A) := by
  exact realTr_rect (A.comp P.subtypeL) P.orthogonalProjectionOnto

theorem trace_complement (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    realTr A = realTr (compress P A) + realTr (compress Pᗮ A) := by
  rw [← trace_compression,← trace_compression,← map_add,← mul_add,
    show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    add_sub_cancel,mul_one]

variable {Y₀ : Rot P}

theorem shadows_compress (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε) :
    ‖compress P (op U) - op Y₀‖ ≤ ε := by
  apply opNorm_le_bound _ nn
  intro v
  rw [sub_apply,op_apply,← norm_coe,Submodule.coe_sub,coe_compress,
    ← starProjection_mem_subspace_eq_self (Y₀ v),← map_sub]
  exact (P.norm_starProjection_apply_le _).trans (a v)

theorem shadows_trace (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε) :
    |realTr (op U)-realTr (op Y₀)| ≤ dR P*ε + dR Pᗮ := by
  rw [trace_complement P,add_sub_right_comm,← map_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (realTr_bound _).trans (mul_le_mul_of_nonneg_left
      (shadows_compress a nn) (dR_nonneg _))
  exact (realTr_bound _).trans (mul_le_of_le_one_right (dR_nonneg _)
    ((compress_le Pᗮ _).trans (norm_op U)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A trace-square estimate for powers after restriction and orthogonal correction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {Y₀ : Rot P}

omit [FiniteDimensional ℝ E] in
theorem shadows_repeat (a : Shadows P.subtypeₗᵢ U Y₀ ε) (j : ℕ) :
    Shadows P.subtypeₗᵢ (U^j) (Y₀^j) (j*ε) := by
  induction j with
  | zero =>
    intro v
    rw [pow_zero,pow_zero]
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    simp
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact ih.mul a

theorem shadows_correlation (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε)
    {i j : ℕ} (h : i < k) (w : j < k)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) :
    adCorrelation Y₀ i j ≤ 2*adCorrelation U i j + 2*δ^2 := by
  have z : Shadows P.subtypeₗᵢ ((U^i)⁻¹*U^j) ((Y₀^i)⁻¹*Y₀^j) (j*ε+i*ε) :=
    (shadows_repeat a i).symm.mul (shadows_repeat a j)
  have e := shadows_trace z (by positivity)
  have c := dR_nonneg P
  have g := e.trans (le_trans (by gcongr) small)
  have u := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at u
  unfold adCorrelation
  nlinarith only [u,sq_nonneg (2*realTr (op ((U^i)⁻¹*U^j)) - realTr (op ((Y₀^i)⁻¹*Y₀^j)))]

theorem shadows_pairs [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2) :
    ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation Y₀ i j ≤ 6*(k:ℝ)*dR E^2 := by
  have b (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) :=
    shadows_correlation a nn (mem_range.mp hi) (mem_range.mp hj) small
  refine (sum_le_sum (fun i hi => sum_le_sum (b i hi))).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith only [light.pairs le_rfl,mul_le_mul_of_nonneg_left dim (Nat.cast_nonneg k)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Many cosine eigenvalues have a small neighbourhood, uniformly inside every large set of indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum
variable {I : Type} [Fintype I] {w : ℝ}

def around (z : I → ℝ) (w : ℝ) (i : I) : Finset I :=
  univ.filter (fun j => |z i-z j| ≤ w)

def Scattered (z : I → ℝ) (w : ℝ) (d m : ℕ) :=
  ∀ A : Finset I, d ≤ 4*A.card → ∃ i ∈ A, (around z w i).card ≤ m

theorem overlap_many (V : Rot E) (A : Finset (Axis E))
    (cost : 16*(k:ℝ)^2*w ≤ 1)
    (many : ∀ i ∈ A, m ≤ (around (angleValues V) w i).card) :
    A.card * (m * ((k:ℝ)/2)^2) ≤ 4 * ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation V i j := by
  rw [← overlap_total]
  refine le_trans ?_ (overlap_rows A (fun i => ∑ j, overlapCost V k i j)
    (fun i => sum_nonneg fun j _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  let T := around (angleValues V) w i
  refine le_trans ?_ (overlap_rows T (overlapCost V k (i,true)) (fun j => sq_nonneg _))
  have h : (m:ℝ) ≤ T.card := Nat.cast_le.mpr (many i hi)
  refine le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => overlap_large V k i j cost (mem_filter.mp hj).2

variable {Y₀ : Rot P} [Nontrivial E]

theorem shadows_scattered (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E < m*k) :
    Scattered (angleValues Y₀) w (finrank ℝ E) m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : dR E ≤ 4*A.card := by unfold dR; exact_mod_cast large
  have h : 384*dR E < (m:ℝ)*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (mul_pos (dR_pos (E := E)) (Nat.cast_pos.mpr r))
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The real trace polynomial in unnormalised units. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem real_signal [Nontrivial E] (V : Rot E) (z : ℂ) (m : ℕ) :
    dR E * (signal m V z).re =
      ∑ j ∈ range m, realTr (op (V^(j+1))) * (z^(j+1)).re := by
  unfold signal realPoly poly
  rw [mul_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [show z*((↑(coeff V i):ℂ)*z^i) = (↑(coeff V i):ℂ)*z^(i+1) by ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,coeff,tau_eq]
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (dR_pos (E := E)).ne',one_mul]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Comparison of the traces on a subspace and its orthogonal complement with the ambient trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ}

theorem dimensions (P : Submodule ℝ E) :
    dR P + dR Pᗮ = dR E := by
  unfold dR
  exact_mod_cast P.finrank_add_finrank_orthogonal

theorem trace_pair (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε) :
    |realTr (op Y₀) + realTr (op Y₁) - realTr (op U)| ≤ dR E * ε := by
  have h := (realTr_bound (compress P (op U)-op Y₀)).trans (mul_le_mul_of_nonneg_left
    (shadows_compress a p) (dR_nonneg _))
  have k := (realTr_bound (compress Pᗮ (op U)-op Y₁)).trans (mul_le_mul_of_nonneg_left
    (shadows_compress b p) (dR_nonneg _))
  rw [trace_complement P (op U),abs_sub_comm,add_sub_add_comm,← map_sub,← map_sub,
    ← dimensions P,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem trace_moment (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (l : j ≤ m) :
    realTr (op (Y₀^j)) * (v^j).re + realTr (op (Y₁^j)) * (v^j).re ≤
      realTr (op (U^j)) * (v^j).re + dR E * (m*ε) := by
  have h := trace_pair (shadows_repeat a j) (shadows_repeat b j) (by positivity)
  have k : |(v^j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) q)
  rw [← add_mul]
  apply sub_le_iff_le_add'.mp
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans (h.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) p) (dR_nonneg _)))

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The first two moments of a truncated geometric sum at the roots of unity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {g : ℕ → ℂ}

def lens (m : ℕ) (z : ℂ) : ℝ := 1 + (∑ j ∈ range m, z^(j+1)).re

theorem Grid.inner_sum (a : Grid N g) (l : m < N) (c : ℂ) :
    ∑ k ∈ range N, (∑ j ∈ range m, (c*g k)^(j+1)).re = 0 := by
  rw [← Complex.re_sum,sum_comm]
  rw [sum_eq_zero fun i hi => a.mono_zero (lt_of_le_of_lt (mem_range.mp hi : i+1 ≤ m) l) c, Complex.zero_re]

theorem Grid.mass (a : Grid N g) (l : m < N) (c : ℂ) :
    ∑ k ∈ range N, lens m (c*g k) = N := by
  simp only [lens, sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one, Grid.inner_sum a l c,add_zero]

theorem Grid.inner_energy (a : Grid N g) (l : m+m < N) (c : ℂ) :
    2 * ∑ k ∈ range N, (∑ j ∈ range m, (c*g k)^(j+1)).re ^ 2 =
      (N:ℝ)*∑ i ∈ range m, (‖c‖^(i+1))^2 := by
  simp only [Complex.re_sum,sq,mul_sum,← mul_assoc,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · have h := mem_range.mp hi
    simpa only [ite_true,sq,← mul_assoc] using a.cross (i := i) (j := i) (by omega) c
  intro j hj ne
  have u := mem_range.mp hi
  have v := mem_range.mp hj
  exact (a.cross (i := j) (j := i) (by omega) c).trans (ite_eq_right ne)

theorem Grid.energy (a : Grid N g) (l : m+m < N) (c : ℂ) :
    (N:ℝ)*∑ i ∈ range m, (‖c‖^(i+1))^2 ≤
      2 * ∑ k ∈ range N, lens m (c*g k) ^ 2 := by
  have h := Grid.inner_energy a l c
  have z := Grid.inner_sum a (show m < N by omega) c
  have r (y : ℝ) : (1+y)^2 = 1 + 2*y + y^2 := by ring
  simp only [lens,r,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,mul_one,z]
  linarith only [h,Nat.cast_nonneg (α := ℝ) N]

theorem Grid.lower (a : Grid N g) (l : m+m < N) (j : K ≤ m)
    (u : ‖z‖ ≤ 1) (b : 1/2 ≤ ‖z‖^K) :
    (N:ℝ)*K ≤ 8 * ∑ k ∈ range N, lens m (z*g k) ^ 2 := by
  have p : ∑ _i ∈ range K, (1/2:ℝ)^2 ≤ ∑ i ∈ range m, (‖z‖^(i+1))^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono j) (fun i _ _ => sq_nonneg _))
    exact sum_le_sum fun i hi => pow_le_pow_left₀ (by norm_num)
      (b.trans (pow_le_pow_of_le_one (norm_nonneg z) u (mem_range.mp hi))) _
  rw [sum_const,card_range,nsmul_eq_mul] at p
  have r := (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) N)).trans (Grid.energy a l z)
  linarith only [r]

theorem lens_upper (l : m < N) (u : ‖z‖ ≤ 1) : lens m z ≤ N := by
  have p : ‖∑ j ∈ range m, z^(j+1)‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum fun j (_ : j ∈ range m) =>
      show ‖z^(j+1)‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) u)
  unfold lens
  have q : (m:ℝ)+1 ≤ N := by exact_mod_cast l
  linarith only [q,(Complex.re_le_norm _).trans p]

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! Sum the nonnegative kernels using traces of powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum

def tracePart (m : ℕ) (V : Rot E) (z : ℂ) : ℝ :=
  ∑ j ∈ range m, realTr (op (V^(j+1))) * (z^(j+1)).re

theorem lens_total (m : ℕ) (V : Rot E) (z : ℂ) :
    ∑ p, Bulk.lens m (doubled V p * z) = 2*dR E + 2*tracePart m V z := by
  unfold Bulk.lens tracePart
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,labels_card,Nat.cast_mul,
    Nat.cast_ofNat,mul_comm (↑(finrank ℝ E):ℝ),← Complex.re_sum,sum_comm,Complex.re_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_pow]
  rw [← sum_mul,doubled_power,← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

theorem tracePart_real [Nontrivial E] (m : ℕ) (V : Rot E) (z : ℂ) :
    tracePart m V z = dR E * (Disc.signal m V z).re := (Disc.real_signal V z m).symm

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The doubled phase sum on two complementary subspaces is controlled by one trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

namespace Spectrum

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ}

theorem trace_sum (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (cost : (m:ℝ)^2*ε ≤ 1) :
    tracePart m Y₀ v + tracePart m Y₁ v ≤ tracePart m U v + dR E := by
  have z : ∀ i ∈ range m, i+1 ≤ m := fun i h => mem_range.mp h
  have h := sum_le_sum (fun i hi => trace_moment a b p q (z i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_left_comm,← mul_assoc (↑m:ℝ),← sq]
  exact mul_le_of_le_one_right (dR_nonneg _) cost

theorem paired_mass [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (cost : (m:ℝ)^2*ε ≤ 1) :
    (∑ i, Bulk.lens m (doubled Y₀ i * v)) + (∑ i, Bulk.lens m (doubled Y₁ i * v)) ≤
       8*dR E + 4*dR E*Bulk.excess (Disc.signal m U v) := by
  have h := trace_sum a b p q cost
  rw [tracePart_real m U v] at h
  have z : (Disc.signal m U v).re-1 ≤ Bulk.excess (Disc.signal m U v) := le_max_left _ _
  have f := mul_le_mul_of_nonneg_left z (dR_nonneg E)
  have e := mul_nonneg (dR_nonneg E) (Bulk.excess_nonneg (Disc.signal m U v))
  rw [lens_total,lens_total]
  linarith only [dimensions P,h,f,e,dR_nonneg E]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The roots of unity form a sampling grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem cycle_grid (p : 0 < N) : Grid N (Disc.phase N) := by
  refine ⟨Disc.phase_norm p,?_,fun _ _ i j => Disc.phase_sum i j⟩
  intro k kp h
  simpa [kp.ne'] using Disc.phase_sum h p

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end
