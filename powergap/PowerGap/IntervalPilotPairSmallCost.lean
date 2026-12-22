/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotFlatPair
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotResponse
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude

/-! Applying an operator in the first slot. Estimates for low rank projections and flat complements. -/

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
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def firstOp (D : E →L[ℝ] G) (T : E ⊗[ℝ] F) := vec (D.comp (mat T))

theorem first_apply (D : E →L[ℝ] G) (T : E ⊗[ℝ] F) (y : F) :
    mat (firstOp D T) y = D (mat T y) := by rw [firstOp,mat_vec,comp_apply]

theorem first_mul (A B : E →L[ℝ] E) (T : E ⊗[ℝ] F) :
    firstOp (A*B) T = firstOp A (firstOp B T) := by
  apply mat_injective
  ext x
  simp only [first_apply]
  rfl

theorem first_sub (D : E →L[ℝ] E) (T W : E ⊗[ℝ] F) :
    firstOp D (T-W) = firstOp D T - firstOp D W := by
  apply mat_injective
  ext x
  simp only [first_apply,map_sub,sub_apply]

theorem first_orth (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    firstOp Pᗮ.starProjection T = T-firstOp P.starProjection T := by
  apply mat_injective
  ext x
  rw [first_apply,map_sub,sub_apply,first_apply,P.starProjection_orthogonal,sub_apply]
  rfl

theorem first_move (P : Submodule ℝ E) (T W : E ⊗[ℝ] F) :
    ⟪firstOp P.starProjection T,W⟫ = ⟪T,firstOp P.starProjection W⟫ := by
  rw [pair_inner (stdOrthonormalBasis ℝ F),pair_inner (stdOrthonormalBasis ℝ F)]
  simp only [first_apply,inner_starProjection_left_eq_right]

theorem first_norm (T : E ⊗[ℝ] F) (D : E →L[ℝ] G) : ‖firstOp D T‖ ≤ ‖D‖ * ‖T‖ := by
  let b := stdOrthonormalBasis ℝ F
  apply le_of_sq_le_sq _ (by positivity)
  rw [pair_norm b,mul_pow,pair_norm b,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [first_apply,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) _

theorem first_contract (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T‖ ≤ ‖T‖ :=
  (first_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)

theorem first_adjoint (P : Submodule ℝ E) (T : E ⊗[ℝ] F) (x : E) :
    adjoint (mat (firstOp P.starProjection T)) x = adjoint (mat T) (P.starProjection x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,adjoint_inner_left,first_apply,inner_starProjection_left_eq_right]

theorem first_rank (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T‖ ≤ √(finrank ℝ P : ℝ)*‖mat T‖ := by
  have eq : commIsometry ℝ E F (firstOp P.starProjection T) =
      firstOp (adjoint (mat T)) (vec P.starProjection) := by
    apply mat_injective
    ext x
    rw [mat_swap,first_adjoint,first_apply,mat_vec]
  rw [← (commIsometry ℝ E F).norm_map (firstOp P.starProjection T),eq]
  apply (first_norm _ _).trans
  rw [adjoint.norm_map,mul_comm]
  have k := rows_bound P (1 : E →L[ℝ] E)
  rw [mul_one] at k
  have q : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by simp)
  exact mul_le_mul_of_nonneg_right (k.trans (mul_le_of_le_one_right (by positivity) q)) (norm_nonneg _)

theorem first_flat (p : 0 ≤ θ) (h : Below (marginal T) P θ) :
    ‖mat (firstOp Pᗮ.starProjection T)‖ ≤ √θ := by
  rw [← adjoint.norm_map (mat _)]
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [first_adjoint,← marginal_sq,mul_pow,sq_sqrt p]
  exact (h _ (Pᗮ.orthogonalProjectionOnto x).prop).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Pᗮ.norm_starProjection_apply_le x) _) p)

theorem first_difference (A B : E →L[ℝ] E) (T : E ⊗[ℝ] F) :
    firstOp (A-B) T = firstOp A T - firstOp B T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_sub,sub_apply]

theorem first_sum (D : E →L[ℝ] E) (T W : E ⊗[ℝ] F) :
    firstOp D (T+W) = firstOp D T + firstOp D W := by
  apply mat_injective
  ext x
  simp only [first_apply,map_add,add_apply]

theorem first_interchange (D : E →L[ℝ] E) (V : Rot E) (U : Rot F) (T : E ⊗[ℝ] F) :
    firstOp D (congrIsometry V U T)-congrIsometry V U (firstOp D T) =
      firstOp (D*op V-op V*D) (congrIsometry (1 : Rot E) U T) := by
  apply mat_injective
  ext x
  obtain ⟨y,rfl⟩ := U.surjective x
  rw [map_sub,sub_apply,first_apply,mat_action,mat_action,first_apply,first_apply,
    mat_action,sub_apply]
  rfl

theorem first_displace (P : Submodule ℝ E) (V : Rot E) (U : Rot F) (T : E ⊗[ℝ] F) :
    ‖firstOp P.starProjection T - congrIsometry V U (firstOp P.starProjection T)‖ ≤
    ‖T - congrIsometry V U T‖ + commError P.starProjection V * ‖T‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (firstOp P.starProjection (congrIsometry V U T)) _).trans
  rw [← first_sub,first_interchange]
  exact add_le_add (first_contract _ _) ((first_norm _ _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map]; rfl))

theorem first_capture {I : Type} {s : Finset I} {U : I → Rot E} {r : ℕ} {δ : ℝ}
    (a : Captures s U r ε δ Q) (rank : finrank ℝ P ≤ r)
    (f : Fixed s U P.starProjection ε) (p : 0 ≤ δ) (T : E ⊗[ℝ] F) :
    ‖firstOp Qᗮ.starProjection (firstOp P.starProjection T)‖ ≤ δ*‖T‖ := by
  rw [← first_mul]
  apply (first_norm _ _).trans
  refine mul_le_mul_of_nonneg_right (opNorm_le_bound _ p fun x => ?_) (norm_nonneg _)
  exact (a.dual rank f (x := P.starProjection x) (P.orthogonalProjectionOnto x).prop p).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) p)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A nearly fixed tensor has a flat complement after removing a small, nearly invariant output space. -/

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
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r : ℕ} {τ : ℝ}

theorem small_output (norm : ‖T‖ ≤ 1) (hard : Rigid s (fun i => op (U i)) r τ)
    (dim : 0 < finrank ℝ E) (room : 2*r ≤ finrank ℝ E)
    (fix : Fixed s U (marginal T) ε) (ok : 4*(finrank ℝ E : ℝ)^4*ε ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P < r ∧
      Fixed s U P.starProjection (4*(finrank ℝ E:ℝ)^4*ε) ∧
      √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection T)‖ ≤ 3/2 := by
  let d := finrank ℝ E
  let θ := 2/(d:ℝ)
  let g := (4*(d:ℝ)^2)⁻¹
  have p : (0:ℝ) < d := Nat.cast_pos.mpr dim
  have gp : 0 < g := by unfold g; positivity
  have tp : 0 < θ := by unfold θ; positivity
  have pay : 1 ≤ (↑(d-r:ℕ):ℝ)*θ := by
    rw [show θ = 2/(d:ℝ) by rfl,← mul_div_assoc,le_div_iff₀ p,one_mul]
    exact_mod_cast (show d ≤ (d-r)*2 by change 2*r ≤ d at room; omega)
  have c := marginal_cov norm
  obtain ⟨b,a,h⟩ := exists_diagonal c.symm
  have e (i) : ⟪marginal T (b i),b i⟫ = a i := by
    rw [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  have k := c.trace b
  simp only [e] at k
  obtain ⟨u,size,sep,lo⟩ := cut_top gp tp pay
    (fun i => (c.positive _).trans_eq (e i)) k
  rw [Fintype.card_fin] at lo
  have f : Fixed s U (axis b u).starProjection (4*(finrank ℝ E:ℝ)^4*ε) := by
    intro z hz
    have v := h.cut (X := op (U z)) sep gp (fix z hz)
    rw [Fintype.card_fin,show g = (4*(finrank ℝ E:ℝ)^2)⁻¹ from rfl,inv_inv] at v
    exact v.trans_eq (by ring)
  refine ⟨axis b u,?_,f,?_⟩
  · rcases hard _ (fun i hi => (f i hi).trans ok) with hr|hr
    · exact hr
    have w := axis_compl_rank b u
    rw [Fintype.card_fin] at w
    unfold d at size
    omega
  have low : Below (marginal T) (axis b u) (θ + (d:ℝ)*g) := fun _ hx => low_quad h lo hx
  refine (mul_le_mul_of_nonneg_left (first_flat (by positivity) low) (by positivity)).trans ?_
  change √(d:ℝ)*√(θ + (d:ℝ)*g) ≤ _
  rw [← Real.sqrt_mul p.le]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  unfold θ g
  field_simp
  linarith

theorem peel_move {V : I → Rot F} (norm : ‖T‖ ≤ 1) (hard : Rigid s (fun i => op (U i)) r τ)
    (dim : 0 < finrank ℝ E) (room : 2*r ≤ finrank ℝ E)
    (fix : ∀ i ∈ s, ‖T - congrIsometry (U i) (V i) T‖ ≤ ε)
    (ok : 8*(finrank ℝ E : ℝ)^4*ε ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P < r ∧
      Fixed s U P.starProjection (8*(finrank ℝ E:ℝ)^4*ε) ∧
      √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection T)‖ ≤ 3/2 ∧
      ∀ i ∈ s, ‖firstOp Pᗮ.starProjection T -
        congrIsometry (U i) (V i) (firstOp Pᗮ.starProjection T)‖ ≤
          (1 + 8*(finrank ℝ E:ℝ)^4)*ε := by
  have f : Fixed s U (marginal T) (2*ε) := fun i hi =>
    (marginal_comm norm _ (V i)).trans (mul_le_mul_of_nonneg_left (fix i hi) (by norm_num))
  have e : 4*(finrank ℝ E:ℝ)^4*(2*ε) = 8*(finrank ℝ E:ℝ)^4*ε := by ring
  obtain ⟨P,rk,w,a⟩ := small_output norm hard dim room f (e.le.trans ok)
  rw [e] at w
  refine ⟨P,rk,w,a,fun i hi => (first_displace _ _ _ _).trans ?_⟩
  rw [add_mul,one_mul,commError,opposite,norm_sub_rev (op (U i)*P.starProjection)]
  exact add_le_add (fix i hi) ((mul_le_of_le_one_right (norm_nonneg _) norm).trans (w i hi))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single recording fixes every vector of the chosen two-slot space on a common rigid subfamily. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1200000

theorem paired_rebase (A B C : Rot E) (X : E ⊗[ℝ] E) :
    ‖X - congrIsometry (B⁻¹*C) (B⁻¹*C) X‖ =
    ‖congrIsometry (A⁻¹*B) (A⁻¹*B) X - congrIsometry (A⁻¹*C) (A⁻¹*C) X‖ := by
  let R := congrIsometry (A⁻¹*B) (A⁻¹*B)
  have q : R (congrIsometry (B⁻¹*C) (B⁻¹*C) X) =
      congrIsometry (A⁻¹*C) (A⁻¹*C) X := by
    apply mat_injective
    unfold R
    rw [mat_act,mat_act,mat_act,← act_mul,mul_assoc,mul_inv_cancel_left]
  rw [← R.norm_map (X - _),map_sub,q]

theorem ScalarCells.pair_cell [Finite I] {w l : ℕ} {H : Submodule ℝ (E ⊗[ℝ] E)}
    {η β γ : ℝ} (a : ScalarCells s U J K r w τ β η)
    (fixed : ∀ b ∈ s, Fixed s (fun i => congrIsometry ((U b)⁻¹*U i) ((U b)⁻¹*U i))
      H.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ γ)
    (room : (l+3)*(finrank ℝ H)^2 ≤ w) :
    ∃ u : Finset I, ∃ V : I → Rot E, Rigid u (fun i => op (V i)) r τ ∧
      ∀ Y ∈ H, ‖Y‖ = 1 → ∀ i ∈ u, ‖Y - congrIsometry (V i) (V i) Y‖ ≤ γ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  refine ⟨u,fun i => (U b)⁻¹*U i,(ok b hb).1,fun Y hy ny i hi => ?_⟩
  rw [paired_rebase (U z)]
  exact (h _ (sub hb) _ (sub hi) (same _ hb _ hi) ⟨Y,hy⟩).trans_eq
    (by rw [show ‖(⟨Y,hy⟩ : H)‖ = 1 from ny,mul_one])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common subfamily fixing any chosen part of a nearly invariant pair space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K : E →L[ℝ] E} {r : ℕ} {δ τ : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E}

theorem ScalarCells.pair_rectangle [Finite I] {w l : ℕ} {H G : Submodule ℝ (E ⊗[ℝ] E)}
    {η β γ : ℝ} (a : ScalarCells s U J K r w τ β η)
    (fixed : ∀ b ∈ s, Fixed s (fun i => congrIsometry ((U b)⁻¹*U i) ((U b)⁻¹*U i))
      H.starProjection δ)
    (subspace : G ≤ H) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ γ)
    (room : (l+3)*(finrank ℝ G * finrank ℝ H) ≤ w) :
    ∃ u : Finset I, ∃ V : I → Rot E, Rigid u (fun i => op (V i)) r τ ∧
      ∀ Y ∈ G, ‖Y‖ = 1 → ∀ i ∈ u, ‖Y - congrIsometry (V i) (V i) Y‖ ≤ γ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_rectangle (fixed z hz) subspace fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  refine ⟨u,fun i => (U b)⁻¹*U i,(ok b hb).1,fun Y hy ny i hi => ?_⟩
  rw [paired_rebase (U z)]
  exact (h _ (sub hb) _ (sub hi) (same _ hb _ hi) ⟨Y,hy⟩).trans_eq
    (by rw [show ‖(⟨Y,hy⟩ : G)‖ = 1 from ny,mul_one])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An almost scalar harmonic matrix must put a positive fraction of its energy on any output cut with flat complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1200000

theorem RankError.first_weight (m : Scaled M) (a : RankError (mat Y-M) r δ)
    (yn : ‖Y‖ = 1) (kill : ⟪vec M,Y⟫ = 0)
    (dim : 1024*r ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*δ ≤ 1/4)
    (flat : √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection Y)‖ ≤ 3/2) :
    1/8 ≤ ‖firstOp P.starProjection Y‖ := by
  obtain ⟨B,Z,k,range,e⟩ := a
  let W := mat Y-M-Z
  have err : ‖vec W‖ ≤ 1/4 := (vec_small e).trans fit
  have eq : Y = vec Z + vec M + vec W := by
    rw [show W = mat Y-M-Z by rfl,vec_sub,vec_sub,vec_mat]
    abel
  have h : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add,eq_sub_of_add_eq eq.symm]
    exact (norm_sub_le Y (vec W)).trans (by linarith only [yn,err])
  have z := low_hs m range (by omega) h
  have root : 32*√(finrank ℝ B:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show 1024*finrank ℝ B ≤ finrank ℝ E by omega)
  have u := rows_test range (mat (firstOp Pᗮ.starProjection Y))
  rw [vec_mat] at u
  have v := mul_le_mul_of_nonneg_right root (norm_nonneg (mat (firstOp Pᗮ.starProjection Y)))
  have low := u.trans (mul_le_mul_of_nonneg_right z (by positivity))
  have high := (real_inner_le_norm (vec Z) (firstOp P.starProjection Y)).trans
    (mul_le_mul_of_nonneg_right z (norm_nonneg _))
  have rem := (real_inner_le_norm (vec W) Y).trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  have test : ⟪vec Z + vec M + vec W,Y⟫ = 1 := by
    have q : ⟪Y,Y⟫ = 1 := (real_inner_self_eq_norm_sq Y).trans (by rw [yn,one_pow])
    exact (congrArg (fun X => ⟪X,Y⟫) eq.symm).trans q
  rw [inner_add_left,inner_add_left,kill] at test
  have w := (le_abs_self _).trans low
  rw [first_orth,inner_sub_right] at w
  rw [first_orth] at v flat
  rw [yn] at rem
  linarith only [test,high,w,rem,v,flat]

theorem weight_transfer (y : ‖Y‖ = 1) (p : 1/8 ≤ ‖firstOp P.starProjection Y‖)
    (e : ‖firstOp Qᗮ.starProjection (firstOp P.starProjection Y)‖ ≤ 1/1024) :
    1/16 ≤ ‖firstOp Q.starProjection Y‖ := by
  let Z := firstOp P.starProjection Y
  have z := norm_nonneg Z
  have eq : ‖Z‖^2 = ⟪Y,Z⟫ := by
    have f : firstOp P.starProjection Z = Z := by
      unfold Z
      rw [← first_mul,show P.starProjection*P.starProjection=P.starProjection from
        by ext x; exact starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop]
    rw [← real_inner_self_eq_norm_sq]
    exact (first_move P Y Z).trans (congrArg _ f)
  have a := real_inner_le_norm (firstOp Q.starProjection Y) Z
  rw [first_move] at a
  have b := real_inner_le_norm Y (firstOp Qᗮ.starProjection Z)
  rw [y,one_mul] at b
  replace b := b.trans e
  rw [first_orth,inner_sub_right,← eq] at b
  exact le_of_not_gt fun bad => by
    have h : 1/8 ≤ ‖Z‖ := p
    nlinarith only [h,a,b,mul_lt_mul_of_pos_right bad (by linarith only [h] : 0 < ‖Z‖)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Capture the left outputs of all large eigenvectors at once, after recording their entire invariant space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1500000

variable {t i h : ℕ} {big : 6000001 ≤ t} {H : Submodule ℝ (E ⊗[ℝ] E)}
  [Finite I] [DecidableEq (Rot E)]

theorem Ready.pair_rows (a : Ready big i h s U J K)
    (fixed : Fixed (relatives s U) (fun V => congrIsometry V V)
      H.starProjection (blockTrack t i h*tower t 20810))
    (dim : finrank ℝ H ≤ t^114000) {G : Submodule ℝ (E ⊗[ℝ] E)}
    (inc : G ≤ H) (cols : finrank ℝ G ≤ t^57000) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      ∀ Y ∈ G, ‖Y‖ = 1 → PairHarmonic J K Y → 1/16 ≤ ‖firstOp Q.starProjection Y‖ := by
  have p := (block_δ big i).le.trans (block_base big i h)
  have ep := mul_nonneg p (tower_pos t 20810).le
  have ee := mul_nonneg p (tower_pos t 20825).le
  have m := mass_record big dim cols
  have hom : ∀ z ∈ s, Fixed s (fun x => congrIsometry ((U z)⁻¹*U x) ((U z)⁻¹*U x))
      H.starProjection (blockTrack t i h*tower t 20810) :=
    fun z hz x hx => fixed _ (mem_image.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,rfl⟩)
  obtain ⟨u,V,hard,act⟩ := ScalarCells.pair_rectangle a.cells hom inc (mass_fit big i h) m
  have cap : ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures u V (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 20825) (tower t 20640)⁻¹ Q := by
    apply CaptureBudget.common (m := 2^(t^20650)) (g := (tower t 20660)⁻¹)
      (τ := (outer big).τ i-4*blockTrack t i h)
    refine ⟨hard,capture_dim big a.rank,ee,inv_pos.mpr (tower_pos _ _),?_,
      inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
    all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
    · exact mass_capture big a.dim a.stage
    · exact capture_small big a.dim
    · exact capture_large big a.dim
  obtain ⟨Q,rank,q⟩ := cap
  refine ⟨Q,rank,fun Y hy yn kill => ?_⟩
  have fit : Fits (mat Y) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
    a.cells.fixed_vector (fun V => congrIsometry V V) mat mat_bound mat_act
      hom ep (record_fits big i h) (by simpa only [one_mul] using
        (mass_record big dim (k := 1) (one_le_pow₀ (by omega : 1 ≤ t)))) ⟨Y,inc hy⟩ yn.le
  have md := mass_dim big a.rank
  have pos : 0 < finrank ℝ E := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  have ok : blockTrack t i h*tower t 20825 ≤ (outer big).τ i-4*blockTrack t i h := by
    refine le_trans ?_ (mass_capture big a.dim a.stage)
    rw [inv_inv]
    have z := le_mul_of_one_le_left ee (tower_one t 20650)
    have w := le_mul_of_one_le_left (ee.trans z) (tower_one t 20660)
    exact (z.trans w).trans (le_mul_of_one_le_left (ee.trans (z.trans w))
      (one_le_pow₀ (by exact_mod_cast pos)))
  have b := mass_peel big a.dim i h
  obtain ⟨P,rk,mv,fl,_⟩ := peel_move yn.le hard pos (by omega) (act Y hy yn) (b.trans ok)
  have f : Fixed u V P.starProjection (blockTrack t i h*tower t 20825) :=
    fun x hx => (mv x hx).trans b
  have tiny : threshold t ≤ 1/2 :=
    inv_le_of_inv_le₀ (by norm_num) (by
      rw [one_div,inv_inv]
      exact_mod_cast (show 2 ≤ t^91450 from (by omega : 2 ≤ t).trans
        (le_self_pow₀ (by omega) (by decide))))
  obtain ⟨w,x,y,z,k⟩ := fit
  refine weight_transfer yn (RankError.first_weight (ScalarList.scaled a.units w x y z) k yn (kill w x y z)
    md ((pair_tail big a.dim).trans (by linarith only [tiny])) fl) ?_
  refine (first_capture q rk.le f (inv_nonneg.mpr (tower_pos _ _).le) Y).trans ?_
  rw [yn,mul_one,one_div]
  exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (tower_big big _ (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A weighted sum of row masses is exactly the energy captured by the projection in the first slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1200000

variable {A B X L : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}

theorem row_sq (P : Submodule ℝ E) (Y : E ⊗[ℝ] E) :
    ⟪Y,firstOp P.starProjection Y⟫ = ‖firstOp P.starProjection Y‖^2 := by
  have f : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop
  have h := first_move P Y (firstOp P.starProjection Y)
  rw [← first_mul,f] at h
  exact h.symm.trans (real_inner_self_eq_norm_sq (firstOp P.starProjection Y))

theorem sum_rows (diag : Diagonal b (mat (raw z)) a) (P : Submodule ℝ E) :
    ∑ i, a i*‖firstOp P.starProjection (b i)‖^2 =
      ∑ y, ‖firstOp P.starProjection (z y)‖^2 := by
  calc
    _ = ∑ i, ⟪mat (raw z) (b i), firstOp P.starProjection (b i)⟫ := by
      refine sum_congr rfl fun i _ => ?_
      rw [diag.eval,real_inner_smul_left,row_sq]
    _ = ∑ i, ∑ y, ⟪z y,b i⟫*⟪b i,firstOp P.starProjection (z y)⟫ := by
      simp only [raw_at,sum_inner,real_inner_smul_left]
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
      rw [← first_move,real_inner_comm (firstOp P.starProjection (z y))]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => (b.sum_inner_mul_inner _ _).trans (row_sq _ _)

theorem reframe_rows (e : X ≃ A × B) (f : OrthonormalBasis A ℝ E) (v : X → E)
    (P : Submodule ℝ E) :
    ∑ y, ‖firstOp P.starProjection (reframe e f v y)‖^2 ≤
      (finrank ℝ P:ℝ)*‖mat (raw v)‖ := by
  classical
  let c := EuclideanSpace.basisFun B ℝ
  let T := assocIsometry ℝ E E (EuclideanSpace ℝ B) (slice e f c v)
  have q := pow_le_pow_left₀ (norm_nonneg _) (first_rank P T) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← marginal_norm] at q
  unfold T at q
  rw [slice_cov,pair_norm (f.tensorProduct c),Fintype.sum_prod_type,sum_comm] at q
  simpa only [pair_norm f,first_apply,OrthonormalBasis.tensorProduct_apply,
    ← mat_slice,slice,pack_at] using q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Mass of the upper spectrum controls its whole contribution to the sum of squares. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1200000

variable {B L : Type} [Fintype B] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}
  {u : Finset L}

theorem harmonic_row (d : Diagonal b (mat (raw z)) a) (kill : ∀ y, PairHarmonic J K (z y))
    {i : L} (p : 0 < a i) : PairHarmonic J K (b i) := by
  intro w x y v
  apply (mul_eq_zero.mp (show a i* _ = (0:ℝ) from ?_)).resolve_left p.ne'
  let M := vec (((w • (1:E →L[ℝ] E) + x • J) + y • K) + v • (J*K))
  refine (real_inner_smul_right M (b i) (a i)).symm.trans ?_
  rw [← d.eval,raw_at,inner_sum]
  exact sum_eq_zero fun j _ => by
    rw [real_inner_smul_right M (z j),show ⟪M,z j⟫ = 0 from kill j w x y v,mul_zero]

theorem pair_trace_bound (d : Diagonal b (mat (raw z)) a) (kill : ∀ y, PairHarmonic J K (z y))
    (nn : ∀ i, 0 ≤ a i)
    (h : ∀ Y ∈ axis b u, ‖Y‖ = 1 → PairHarmonic J K Y → 1/16 ≤ ‖firstOp Q.starProjection Y‖) :
    ∑ i ∈ u, a i ≤ 256*∑ y, ‖firstOp Q.starProjection (z y)‖^2 := by
  rw [← sum_rows d,mul_sum]
  refine le_trans (b := ∑ i ∈ u, 256*(a i*‖firstOp Q.starProjection (b i)‖^2))
    (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (nn _) (sq_nonneg _))))
  rcases (nn i).eq_or_lt with v|v
  · rw [← v,zero_mul,mul_zero]
  have m := h (b i) (subset_span ⟨(⟨i,hi⟩:u),rfl⟩) (b.orthonormal.norm_eq_one i) (harmonic_row d kill v)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) m 2) v.le]

theorem upper_squares (d : Diagonal b (mat (raw z)) a) (nn : ∀ i, 0 ≤ a i)
    {θ w : ℝ} (p : 0 ≤ θ) (tr : ∑ i, a i ≤ 1)
    (low : ∀ i ∉ u, a i ≤ θ) (pay : ∑ i ∈ u, a i ≤ w) :
    ‖raw z‖^2 ≤ w^2 + θ := by
  classical
  rw [pair_norm b]
  have eq (i) : ‖mat (raw z) (b i)‖^2 = a i^2 := by
    rw [d.eval,norm_smul,Real.norm_of_nonneg (nn _),b.orthonormal.norm_eq_one,mul_one]
  simp only [eq]
  rw [← sum_add_sum_compl u]
  apply add_le_add
  · have v : 0 ≤ ∑ i ∈ u, a i := sum_nonneg (fun _ _ => nn _)
    refine le_trans ?_ (pow_le_pow_left₀ v pay 2)
    rw [sq (∑ i ∈ u, a i),sum_mul]
    exact sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => nn j) hi) (nn _)
  · refine le_trans ?_ (mul_le_of_le_one_right p tr)
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg p (nn _)))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (low _ (mem_compl.mp hi)) (nn _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Selecting a few directions from the high spectrum suffices for the full square sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

theorem few_expensive {L : Type} {a : L → ℝ} {u : Finset L} {w θ : ℝ} {k : ℕ}
    (pos : 0 < k) (scale : 1 ≤ (k:ℝ)^2*θ)
    (low : ∀ i ∉ u, a i ≤ θ)
    (pay : ∀ v ⊆ u, v.card ≤ k → ∑ i ∈ v, a i ≤ w) :
    ∃ v ⊆ u, v.card ≤ k ∧ ∀ i ∉ v, a i ≤ w^2+θ := by
  classical
  let v := u.filter fun i => w < (k:ℝ)*a i
  have kp : (0:ℝ) < k := by exact_mod_cast pos
  refine ⟨v,filter_subset _ _,?_,?_⟩
  · by_contra! h
    obtain ⟨s,sub,card⟩ := exists_subset_card_eq h.le
    have nn : s.Nonempty := card_pos.mp (card.symm ▸ pos)
    have bad : ∑ _i ∈ s, w < ∑ i ∈ s, (k:ℝ)*a i :=
      sum_lt_sum_of_nonempty nn (fun i hi => (mem_filter.mp (sub hi)).2)
    rw [sum_const,nsmul_eq_mul,card,← mul_sum] at bad
    exact bad.not_ge (mul_le_mul_of_nonneg_left (pay s (sub.trans (filter_subset _ _)) card.le) kp.le)
  intro i hi
  by_cases h : i ∈ u
  · have cut : (k:ℝ)*a i ≤ w := le_of_not_gt fun b => hi (mem_filter.mpr ⟨h,b⟩)
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos kp)
    nlinarith only [mul_le_mul_of_nonneg_left cut kp.le,scale,sq_nonneg ((k:ℝ)*w-1),
      mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg w)]
  exact (low i h).trans (le_add_of_nonneg_left (sq_nonneg _))

variable {E B L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}
  {u : Finset L}

theorem selective_squares (d : Diagonal b (mat (raw z)) a) (nn : ∀ i, 0 ≤ a i)
    {θ w : ℝ} {k : ℕ} (pos : 0 < k) (scale : 1 ≤ (k:ℝ)^2*θ)
    (p : 0 ≤ θ) (tr : ∑ i, a i ≤ 1) (low : ∀ i ∉ u, a i ≤ θ)
    (pay : ∀ v ⊆ u, v.card ≤ k → ∑ i ∈ v, a i ≤ w) :
    ‖raw z‖^2 ≤ (2*w)^2 + θ := by
  obtain ⟨v,sub,card,small⟩ := few_expensive pos scale low pay
  refine (upper_squares d nn (by positivity) tr small (pay v sub card)).trans ?_
  nlinarith only [sq_nonneg w]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The compression of the first marginal bounds the whole high spectral mass of every two-slot marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 1500000

variable {t i h : ℕ} {big : 6000001 ≤ t} {H : Submodule ℝ (E ⊗[ℝ] E)}
  [Finite I] [DecidableEq (Rot E)]

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  {e : X ≃ A × B} {b : OrthonormalBasis A ℝ E} {v : X → E}

theorem Ready.pair_mass (p : Ready big i h s U J K) (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fix : moves (relatives s U) (fun V => congrIsometry V V) (reframe e b v)
      (blockTrack t i h*tower t 20760))
    (kill : ∀ y, PairHarmonic J K (reframe e b v y)) :
    purity e v ≤ (512*(power t (splitSize t (finrank ℝ E))*‖mat (raw v)‖))^2 + 2*(power t 114000)⁻¹ := by
  rw [purity_eq e b]
  let z := reframe e b v
  have mass : ∑ y, ‖z y‖^2 ≤ 1 := (reframe_total e b v).le.trans n
  have c : Covariance (mat (raw z)) := by
    obtain ⟨F,_,_,_,f,_⟩ := fix
    rw [← pack_cov f]
    apply marginal_cov
    apply le_of_sq_le_sq _ zero_le_one
    rwa [pack_norm,one_pow]
  obtain ⟨f,a,d⟩ := exists_diagonal c.symm
  have eq (j) : ⟪mat (raw z) (f j),f j⟫ = a j := by
    rw [d.eval,real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq (f j),f.orthonormal.norm_eq_one,one_pow,mul_one]
  have nn (j) : 0 ≤ a j := (c.positive _).trans_eq (eq j)
  have tr := c.trace f
  simp only [eq] at tr
  have pay : 1 ≤ (↑(t^114000:ℕ):ℝ)*(power t 114000)⁻¹ :=
    (mul_inv_cancel₀ (power_pos big 114000).ne').ge
  obtain ⟨u,k,sep,lo⟩ := cut_top (inv_pos.mpr (tower_pos t 3)) (inv_pos.mpr (power_pos big _)) pay nn tr
  have stab : Fixed (relatives s U) (fun V => congrIsometry V V)
      (axis f u).starProjection (blockTrack t i h*tower t 20810) := by
    intro V hv
    have h := d.cut (X := op (congrIsometry V V)) sep (inv_pos.mpr (tower_pos t 3))
      (fix.comm mass V hv)
    refine h.trans ?_
    rw [Fintype.card_fin,finrank_tensorProduct]
    exact pair_stability big p.dim _ _
  have tp : 0 < t := by omega
  have scale : 1 ≤ (↑(t^57000 : ℕ):ℝ)^2 * (2*(power t 114000)⁻¹) := by
    have e : (↑(t^57000 : ℕ):ℝ)^2 = power t 114000 := by
      unfold power
      rw [← Nat.cast_pow,← pow_mul]
    rw [e,mul_left_comm,mul_inv_cancel₀ (power_pos big _).ne',mul_one]
    norm_num
  rw [show (512:ℝ) = 2*256 by norm_num,mul_assoc (2:ℝ) 256]
  refine selective_squares d nn (by positivity) scale (by have := power_pos big 114000; positivity)
    tr (u := u) ?_ ?_
  · intro j hj
    have low := lo j hj
    rw [Fintype.card_fin,finrank_tensorProduct] at low
    have a := Nat.mul_le_mul_right (t^114000) (Nat.mul_le_mul p.dim p.dim)
    rw [← pow_add,← pow_add] at a
    have z := (Nat.cast_le.mpr a : (↑(finrank ℝ E * finrank ℝ E * t^114000:ℕ):ℝ) ≤ power t (300001+300001+114000)).trans
      (polynomial_le_tower big (by decide) 3 (by decide))
    rw [Nat.cast_mul] at z
    rw [two_mul]
    refine low.trans (add_le_add le_rfl ?_)
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),← div_eq_inv_mul,
      le_div_iff₀ (power_pos big _)]
    exact z
  intro M sub card
  have inc : axis f M ≤ axis f u := Submodule.span_mono (by
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,sub j.prop⟩,rfl⟩)
  obtain ⟨Q,rk,w⟩ := Ready.pair_rows p stab ((axis_rank f u).le.trans k) inc
    ((axis_rank f M).le.trans card)
  exact (pair_trace_bound d kill nn w).trans (mul_le_mul_of_nonneg_left
    ((reframe_rows e b v Q).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr rk) (norm_nonneg _))) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The high mass is squared in the sampling variance. Even a split rank larger than the sample length is affordable. -/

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

theorem small_cost {j d f r w m k m₀ : ℝ} (dp : 0 < d) (fp : 0 ≤ f) (wp : 0 < w)
    (jp : 0 ≤ j) (mp : 0 < m) (kp : 0 < k) (flat : d*f ≤ 10)
    (test : j*(2/m) ≤ 2/w) (sm : j*(2/m) ≤ 1/2)
    (high : k*r^2 ≤ w*d) (low : k*d ≤ w*m₀)
    (tail : k*d ≤ w*w) (ap : 0 < m₀) :
    k*d*(2*((2/m)*(j*((512*(r*f))^2+2*m₀⁻¹))+(2/m)^2*j^2+2*(j*(2/m))^3)) ≤ 10^9 := by
  let x := j*(2/m)
  have xp : 0 ≤ x := by unfold x; positivity
  have scaled : w*x ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ wp).mp test
  have hi : k*d*(x*((512*(r*f))^2)) ≤ 512^2*2*10^2 := by
    apply le_of_mul_le_mul_right _ dp
    calc
      _ = 512^2*(k*r^2)*x*(d*f)^2 := by ring
      _ ≤ 512^2*(w*d)*x*10^2 := by gcongr
      _ = 512^2*(w*x)*10^2*d := by ring
      _ ≤ _ := by gcongr
  have lo : k*d*(x*(2*m₀⁻¹)) ≤ 4 := by
    rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ ap]
    linarith only [mul_le_mul_of_nonneg_right low xp,mul_le_mul_of_nonneg_right scaled ap.le]
  have u : k*d*x^2 ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans ?_
    rw [← sq,← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) scaled 2).trans_eq (by norm_num)
  have v : k*d*(2*x^3) ≤ 4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) u
    linarith only [mul_le_mul_of_nonneg_right (show x ≤ 1/2 from sm) (sq_nonneg x)]
  unfold x at hi lo u v
  linarith only [hi,lo,u,v]

theorem small_debit {t d j : ℕ} {f : ℝ} (big : 6000001 ≤ t)
    (dim : d ≤ t^300001) (sz : t^((splitSize t d)+(splitSize t d)+520) ≤ t^287199*d)
    (ord : j ≤ t^65) (dp : 0 < (d:ℝ)) (fp : 0 ≤ f) (flat : (d:ℝ)*f ≤ 10) :
    2*((2/power t 287264)*((j:ℝ)*((512*(power t (splitSize t d)*f))^2+2*(power t 114000)⁻¹))+
      (2/power t 287264)^2*(j:ℝ)^2+2*((j:ℝ)*(2/power t 287264))^3)
      ≤ (power t 300518)⁻¹ * samplingScale (power t 300001) d := by
  have test := sample_fit big ord
  have wp := power_pos big 287199
  have kp := power_pos big 520
  have a : (j:ℝ)*(2/power t 287264) ≤ 1/2 := by
    refine test.trans ?_
    rw [div_le_div_iff₀ wp (by norm_num)]
    linarith only [power_big big 287199 (by decide)]
  have high : power t 520*(power t (splitSize t d))^2 ≤ power t 287199*d := by
    rw [sq,power_mul,mul_comm,power_mul]
    unfold power
    exact_mod_cast sz
  have low (k : ℕ) (h : 300521 ≤ 287199+k) : power t 520*(d:ℝ) ≤ power t 287199*power t k := by
    rw [power_mul]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dim) kp.le).trans ?_
    change power t 520*power t 300001 ≤ _
    rw [power_mul]
    exact power_mono big h
  have g := small_cost dp fp wp (Nat.cast_nonneg j) (power_pos big _) kp
    flat test a high (low _ (by decide : 300521 ≤ 287199+114000)) (low _ (by decide)) (power_pos big _)
  refine le_of_mul_le_mul_left (g.trans ?_) (mul_pos kp dp)
  unfold samplingScale
  have bp := power_pos big 300518
  rw [mul_left_comm (power t 520*d),← mul_div_assoc,
    mul_right_comm _ (d:ℝ),mul_div_cancel_right₀ _ dp.ne',power_mul,← div_eq_inv_mul,
    le_div_iff₀ bp]
  exact power_gain_two big (by decide) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
