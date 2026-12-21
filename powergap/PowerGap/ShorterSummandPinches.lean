/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.ShorterCircleKernel
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterPartOrbit
public import PowerGap.ShorterPlaneBounds
public import PowerGap.ShorterProductDegree
public import PowerGap.ShorterResonanceKill
public import PowerGap.Threshold

/-! Symmetrization gives no additional degree. Removing one label produces one power sum and a correction for each possible collision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B I : Type} [Fintype B] [DecidableEq B] {W : Submodule ℝ (I → ℝ)}
  {z : I → B → ℂ} {n : ℕ}

theorem PowerSums.symmetric (v : PowerSums W z) (s : Finset B) (p q : B → ℕ) :
    Degree W (length s p q) (fun i => symmetricSum s p q (z i)) := by
  induction s using Finset.induction_on generalizing p q with
  | empty =>
    simp only [symmetricSum,length,monomial,prod_empty,sum_empty]
    exact Degree.const _
  | @insert a s ha ih =>
    have cp : ((sᶜ).card:ℂ) ≠ 0 := by
      have g := card_pos.mpr (show (sᶜ).Nonempty from ⟨a,mem_compl.mpr ha⟩)
      exact_mod_cast g.ne'
    apply Degree.cancel (c := ((sᶜ).card:ℂ)) _ cp
    simp_rw [symmetric_identity ha]
    apply Degree.sub
    · have e : length (insert a s) p q = (p a+q a) + length s p q := sum_insert ha
      rw [e]
      exact (v.atom_degree _ _).mul (ih p q)
    apply Degree.sum s (fun b i => ∑ σ : Equiv.Perm B,
      atom (p a) (q a) (z i (σ b)) * monomial s p q (z i ∘ σ))
    intro b hb
    have g := ih (augment p a b) (augment q a b)
    rw [merge_cost ha hb] at g
    simpa only [symmetricSum,merge_atom hb,Function.comp_apply] using g

theorem PowerSums.word (v : PowerSums W z) {f : (B → ℂ) → ℂ} (h : Word n f) :
    Degree W n (fun i => ∑ σ : Equiv.Perm B, f (z i ∘ σ)) := by
  induction h with
  | basic p q l => exact (v.symmetric univ p q).mono v.one l
  | scale c _ ih =>
    simp_rw [← mul_sum]
    exact ih.scale c
  | add _ _ a b =>
    simp_rw [sum_add_distrib]
    exact a.add b

theorem PowerSums.averaged (v : PowerSums W z) {f : (B → ℂ) → ℂ} (h : Word n f) :
    Degree W n (fun i => average B (fun σ => f (z i ∘ σ))) :=
  (v.word h).scale _

theorem detector_degree {N t M m H : ℕ}
    (f : Interpolator M m H (weight N) (Fin (width t)))
    (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t)) (v : PowerSums W z) :
    (fun j => detector f p i (z j)) ∈ W^(orderDegree N t M m) :=
  (v.averaged (trial_degree f p i)).re

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! An orthogonal map commuting with a complex structure gives a list of unit phases realizing every normalized moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Without a complex structure each cosine is represented by a conjugate pair. No choice of eigenvalue labels is required to vary continuously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! In the cosine eigenbasis, double each eigenvalue to the conjugate pair of phases and compute the column overlaps. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Nearby cosines give nearby phases on the upper semicircle, including at the endpoints. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Evaluation of the full overlap sum and the contribution of close pairs of cosine eigenvalues. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Unnormalized traces change by at most the codimension plus the rank times the operator error. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A trace-square estimate for powers after restriction and orthogonal correction. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Many cosine eigenvalues have a small neighbourhood, uniformly inside every large set of indices. -/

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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Spectral gaps are stable under unions and differences. Close to each index there is a separated set. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

theorem separated_union (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s ∪ t) z g := by
  intro i hi j hj
  rcases mem_union.mp hi with u|v
  · exact a i u j (fun h => hj (mem_union.mpr (Or.inl h)))
  exact b i v j (fun h => hj (mem_union.mpr (Or.inr h)))

theorem separated_sdiff (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s \ t) z g := by
  intro i hi j hj
  obtain ⟨u,v⟩ := mem_sdiff.mp hi
  by_cases r : j ∈ s
  · rw [abs_sub_comm]
    exact b j (Classical.byContradiction fun x => hj (mem_sdiff.mpr ⟨r,x⟩)) i v
  exact a i u j r

variable [Fintype I]

theorem ball_inside (a : Rotations.Separated s z g) {i : I} (hi : i ∈ s)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) :
    ∃ t ⊆ s, i ∈ t ∧ t ⊆ around z w i ∧ Rotations.Separated t z g := by
  obtain ⟨h,p,q,x⟩ := empty_bin (fun j => |z i-z j|) pos
  let t := s.filter (fun j => |z i-z j| ≤ h)
  refine ⟨t,filter_subset _ _,mem_filter.mpr ⟨hi,by simpa using p⟩,?_,?_⟩
  · intro j u
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.trans (q.trans size)⟩
  intro j u k v
  obtain ⟨b,c⟩ := mem_filter.mp u
  by_cases d : k ∈ s
  · have l := (x k).resolve_left (fun y => v (mem_filter.mpr ⟨d,y⟩))
    have o := abs_add_le (z i-z j) (z j-z k)
    rw [sub_add_sub_cancel] at o
    linarith only [c,l,o]
  exact a j b k d

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Fill a separated summand to the target size with less than twice the target rank. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

variable [Fintype I]

theorem Scattered.pack (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w)
    (far : Rotations.Separated s z g) (many : d + 4*m ≤ 4*s.card) :
    ∃ t ⊆ s, m ≤ t.card ∧ t.card ≤ 2*m ∧ Rotations.Separated t z g := by
  let B := s.powerset.filter (fun t => t.card ≤ m ∧ Rotations.Separated t z g)
  have ne : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨t,ht,last⟩ := exists_max_image _ Finset.card ne
  obtain ⟨h,u,v⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp h
  have count : d ≤ 4*(s \ t).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨i,a,b⟩ := light _ count
  obtain ⟨r,y,p,j,k⟩ := ball_inside (separated_sdiff far v) a pos size
  have incl := union_subset sub (y.trans sdiff_subset)
  have cut := separated_union v k
  refine ⟨t ∪ r,incl,?_,(card_union_le _ _).trans ?_,cut⟩
  · by_contra! less
    have strict : t ⊂ t ∪ r :=
      ⟨subset_union_left,fun e => (mem_sdiff.mp a).2 (e (mem_union.mpr (Or.inr p)))⟩
    exact (card_lt_card strict).not_ge
      (last _ (mem_filter.mpr ⟨mem_powerset.mpr incl,less.le,cut⟩))
  have l := (card_le_card j).trans b
  omega

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Select a specified number of disjoint summands with a quantitative gap on each boundary. -/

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

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

structure Selection (z : I → ℝ) (g : ℝ) (m : ℕ) (c : Finset (Finset I)) : Prop where
  disjoint : (c : Set (Finset I)).PairwiseDisjoint id
  dims : ∀ t ∈ c, m ≤ t.card ∧ t.card ≤ 2*m
  gaps : ∀ t ∈ c, Rotations.Separated t z g

variable [Fintype I]

theorem Scattered.chunks (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    (far : Rotations.Separated s z g) (many : d + 8*q*m ≤ 4*s.card) :
    ∃ c : Finset (Finset I), c.card = q ∧ Selection z g m c ∧ ∀ t ∈ c, t ⊆ s := by
  induction q generalizing s with
  | zero =>
    refine ⟨∅,rfl,⟨?_,by simp,by simp⟩,by simp⟩
    intro i hi
    simp at hi
  | succ q ih =>
    rw [Nat.mul_succ,add_mul] at many
    obtain ⟨t,u,x,y,h⟩ := light.pack pos size far (by omega)
    obtain ⟨c,a,b,f⟩ := ih (separated_sdiff far h) (by rw [card_sdiff_of_subset u]; omega)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    refine ⟨insert t c,by rw [card_insert_of_notMem ne,a],⟨?_,?_,?_⟩,?_⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact (e rfl).elim
      · exact z _ hj₀
      · exact (z _ hi₀).symm
      exact b.disjoint hi₀ hj₀ e
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,y⟩
      exact b.dims _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact b.gaps _ hi
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact u
    exact (f i hi).trans sdiff_subset

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Averaging over a reflection removes one commutator without enlarging the other errors. -/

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

def symmetrize (U : Rot E) (A : E →L[ℝ] E) := blend A (op U*A*op U)

omit [FiniteDimensional ℝ E] in
theorem symm_bound (U : Rot E) (A : E →L[ℝ] E) :
    ‖symmetrize U A‖ ≤ ‖A‖ :=
  blend_bound le_rfl (by rw [op_right,op_left])

omit [FiniteDimensional ℝ E] in
theorem symm_fixed (square : U*U = 1) (A : E →L[ℝ] E) :
    symmetrize U A * op U = op U * symmetrize U A := by
  have s : op U * op U = 1 := by rw [← map_mul,square,map_one]
  rw [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
    mul_assoc (op U*A),s,mul_one,← mul_assoc (op U) (op U*A),
    ← mul_assoc (op U) (op U),s,one_mul,add_comm]

omit [FiniteDimensional ℝ E] in
theorem symm_dist (square : U*U = 1) (err : commError A U ≤ δ) :
    ‖symmetrize U A - A‖ ≤ δ := by
  have h : A - symmetrize U A = ((1:ℝ)/2) • ((A*op U-op U*A)*op U) := by
    rw [symmetrize,blend,sub_mul,mul_assoc A,← map_mul,square,map_one,mul_one]
    module
  rw [norm_sub_rev,h,norm_smul,Real.norm_of_nonneg (by norm_num),op_right]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans err

omit [FiniteDimensional ℝ E] in
theorem symm_error (com : op V*op U = op U*op V) (A : E →L[ℝ] E) :
    commError (symmetrize U A) V ≤ commError A V := by
  have e : symmetrize U A*op V-op V*symmetrize U A =
      symmetrize U (A*op V-op V*A) := by
    simp only [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
      ← smul_sub,mul_sub,sub_mul]
    rw [mul_assoc (op U*A),← com,← mul_assoc (op U*A),mul_assoc (op U) A,
      ← mul_assoc (op V) (op U*A),← mul_assoc (op V) (op U),com,
      mul_assoc (op U) (op V)]
    abel_nf
  rw [commError,e]
  exact symm_bound _ _

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The cost of enforcing a finite list of commuting reflection symmetries adds linearly. -/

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

variable {I : Type} [DecidableEq I] {s : Finset I} {R : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem symmetrize_family (square : ∀ i ∈ s, R i * R i = 1)
    (com : ∀ i ∈ s, ∀ j ∈ s, op (R i)*op (R j) = op (R j)*op (R i))
    (err : ∀ i ∈ s, commError A (R i) ≤ δ) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ ‖A‖ ∧ ‖B-A‖ ≤ s.card*δ ∧
      (∀ i ∈ s, B*op (R i) = op (R i)*B) ∧
      ∀ V : Rot E, (∀ i ∈ s, op V*op (R i) = op (R i)*op V) →
        commError B V ≤ commError A V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,by simp,by simp,fun _ _ => le_rfl⟩
  | @insert i s hi ih =>
    have inc : s ⊆ insert i s := subset_insert _ _
    have e := mem_insert_self i s
    obtain ⟨B,b,y,z,q⟩ := ih (fun j v => square _ (inc v))
      (fun j v k w => com _ (inc v) _ (inc w)) (fun j v => err _ (inc v))
    have h := q (R i) (fun j v => com _ e _ (inc v))
    have p := symm_dist (square _ e) (h.trans (err _ e))
    refine ⟨symmetrize (R i) B,(symm_bound _ _).trans b,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ B _).trans (add_le_add p y)
    · intro j v
      rcases mem_insert.mp v with rfl|w
      · exact symm_fixed (square _ e) _
      have a := symm_error (com j (inc w) i e) B
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [commError,z j w,sub_self,norm_zero] using a)
        (norm_nonneg _)
    intro V r
    exact (symm_error (r i e) B).trans (q _ (fun j w => r _ (inc w)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
