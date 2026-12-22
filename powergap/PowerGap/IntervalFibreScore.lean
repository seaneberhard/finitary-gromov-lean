/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalKernelFlip
public import PowerGap.IntervalScoreOdds
public import PowerGap.PilotPrelude

/-! Directional energy of a law and a second averaging step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def beam (ν : Law E) (B : E →L[ℝ] E) (x : E) :=
  ν.mean (fun V => ‖B (V⁻¹ x)‖^2)

def smoothBeam (μ ν : Law E) (B : E →L[ℝ] E) (x : E) :=
  μ.mean (fun U => beam ν B (U⁻¹ x))

theorem avg_mono (μ : Law E) {f g : Rot E → ℝ} (h : ∀ X, f X ≤ g X) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i.2) (μ.pos i hi)

theorem avg_switch (μ ν : Law E) (f : Rot E → Rot E → ℝ) :
    μ.mean (fun U => ν.mean (fun V => f U V)) =
    ν.mean (fun V => μ.mean (fun U => f U V)) := by
  simp only [Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem beam_scale (ν : Law E) (B : E →L[ℝ] E) (c : ℝ) (x : E) :
    beam ν B (c • x) = c^2*beam ν B x := by
  simp only [beam,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,expect_scale]

theorem beam_cap (ν : Law E) (h : ∀ x, ‖x‖ = 1 → beam ν B x ≤ a) (x : E) :
    beam ν B x ≤ a*‖x‖^2 := by
  by_cases e : x = 0
  · simp [e,beam,Law.mean_const]
  have p := norm_pos_iff.mpr e
  have t : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  have w := h _ t
  rw [beam_scale,inv_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < ‖x‖^2)] at w
  exact w

theorem beam_unit (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) :
    |beam ν B x| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ beam ν B x from sum_nonneg fun i hi =>
    mul_nonneg (ν.pos i hi) (sq_nonneg _))]
  apply Law.mean_le
  intro U
  have k := (B.le_opNorm (U⁻¹ x)).trans (mul_le_mul_of_nonneg_right nb (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map,one_mul] at k
  exact pow_le_one₀ (norm_nonneg _) (k.trans nx)

theorem beam_update [DecidableEq (Rot E)] (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1)
    (B : E →L[ℝ] E) (x : E) :
    beam (restarted μ ν tp ts) B x = θ*‖B x‖^2+(1-θ)*smoothBeam μ ν B x := by
  rw [beam,restarted_mean]
  simp only [smoothBeam,beam,mul_inv_rev,inv_one]
  rfl

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A reflection kills the mixed term between the exceptional subspace and its orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E]

theorem mirror_test (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (flip : Admissible Q J K U) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) :
    |law.mean (fun V => ⟪V⁻¹ x,y⟫^2) -
      law.mean (fun V => ⟪V⁻¹ (U⁻¹ x),y⟫^2)| ≤ (tower t 318810)⁻¹ := by
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have a := h U flip fit (fun _ => y) (fun _ => x) (fun _ => ny) (fun _ => nx)
  have q (V : Rot E) : ⟪(U*V) y,x⟫ = ⟪V⁻¹ (U⁻¹ x),y⟫ := by
    rw [ray_flip_inner,mul_inv_rev];rfl
  have m (V : Rot E) : ⟪V y,x⟫ = ⟪V⁻¹ x,y⟫ := ray_flip_inner _ _ _
  unfold testProd at a
  simpa only [prod_const,card_univ,Fintype.card_fin,q,m] using a

theorem mirror_move (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (flip : Admissible Q J K U) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1) :
    beam law B x - beam law B (U⁻¹ x) ≤ dR E * (tower t 318810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  unfold beam
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    (mirror_test big h flip nx (nz i)))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

theorem mirror_split [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 318810)⁻¹ ≤ δ) :
    beam law B x ≤ beam law B (P.starProjection x) +
      ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ := by
  obtain ⟨U,hU,flip⟩ := kernel_flip s p x
  have mv := (mirror_move big h hU nx nb).trans dust
  have cut := starProjection_add_starProjection_orthogonal (K := P) x
  have eq : U⁻¹ x = P.starProjection x - Pᗮ.starProjection x := by
    rw [two_smul] at flip
    calc
      _ = x-(Pᗮ.starProjection x+Pᗮ.starProjection x) := by rw [← flip];abel
      _ = _ := by conv_lhs => lhs;rw [← cut]
                  abel
  have par (V : Rot E) : ‖B (V⁻¹ x)‖^2 + ‖B (V⁻¹ (U⁻¹ x))‖^2 =
      2*(‖B (V⁻¹ (P.starProjection x))‖^2 + ‖B (V⁻¹ (Pᗮ.starProjection x))‖^2) := by
    rw [eq,show V⁻¹ x = V⁻¹ (P.starProjection x) + V⁻¹ (Pᗮ.starProjection x) by
      rw [← map_add,cut],map_add,map_sub,map_sub,norm_add_sq_real,norm_sub_sq_real]
    ring
  have pair : beam law B x + beam law B (U⁻¹ x) =
      2*(beam law B (P.starProjection x)+beam law B (Pᗮ.starProjection x)) := by
    unfold beam
    rw [← Law.mean_add,← Law.mean_add,← expect_scale]
    simp_rw [par]
  have w : Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ := p ▸ Pᗮ.starProjection_apply_mem _
  have u : beam law B (Pᗮ.starProjection x) ≤ ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ) :=
    (ray_input big h s dim nb w).trans (mul_le_mul_of_nonneg_left (add_le_add_right dust _) (sq_nonneg _))
  have dp := (mul_nonneg (dR_nonneg _) (inv_pos.mpr (tower_pos _ _)).le).trans dust
  linarith only [pair,mv,u,dp]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Convolving on the left by an almost invariant law flattens every directional energy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

theorem spread_contraction (nb : ‖B‖ ≤ 1) (x : E) : ‖B x‖ ≤ ‖x‖ :=
  (B.le_opNorm x).trans ((mul_le_mul_of_nonneg_right nb (norm_nonneg x)).trans_eq (one_mul _))

theorem spread_lip (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1)
    (dist : ‖x-y‖ ≤ ε) : ‖B x‖^2 - ‖B y‖^2 ≤ 2*ε := by
  have a : ‖B x‖ - ‖B y‖ ≤ ε := (norm_sub_norm_le (B x) (B y)).trans
    (by rw [← map_sub];exact (spread_contraction nb _).trans dist)
  have p : 0 ≤ ε := (norm_nonneg _).trans dist
  have s := add_le_add ((spread_contraction nb x).trans nx) ((spread_contraction nb y).trans ny)
  linarith only [mul_le_mul_of_nonneg_right a (add_nonneg (norm_nonneg (B x)) (norm_nonneg (B y))),
    mul_le_mul_of_nonneg_left s p]

theorem beam_lip (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1)
    (dist : ‖x-y‖ ≤ ε) : beam ν B x - beam ν B y ≤ 2*ε := by
  rw [sub_le_iff_le_add,beam,beam,← ν.mean_const (2*ε),← Law.mean_add]
  apply avg_mono
  intro U
  rw [← sub_le_iff_le_add]
  exact spread_lip (ε := ε) (x := U⁻¹ x) (y := U⁻¹ y) nb (by rwa [LinearIsometryEquiv.norm_map])
    (by rwa [LinearIsometryEquiv.norm_map])
    (by rwa [← map_sub,LinearIsometryEquiv.norm_map])

theorem spread_move [FiniteDimensional ℝ E] (h : μ.Compares H ε ε ε) (p : 0 ≤ ε) (s : ε ≤ 1)
    (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (u : U ∈ H) :
    smoothBeam μ ν B x ≤ smoothBeam μ ν B (U x) + 8*ε := by
  let f := fun V : Rot E => beam ν B (V⁻¹ (U x))
  have small (V : Rot E) : |f V| ≤ 1 :=
    beam_unit ν nb (by simpa only [LinearIsometryEquiv.norm_map] using nx)
  have shift (V W : Rot E) (z : ‖op V-op W‖ ≤ ε) : f V-f W ≤ 2*ε := by
    apply beam_lip (x := V⁻¹ (U x)) (y := W⁻¹ (U x)) ν nb (by simpa only [LinearIsometryEquiv.norm_map] using nx)
      (by simpa only [LinearIsometryEquiv.norm_map] using nx)
    have k : ‖op V⁻¹ - op W⁻¹‖ ≤ ε := by
      rwa [← adj_op_inv V,← adj_op_inv W,← map_sub,adjoint.norm_map]
    exact ((op V⁻¹ - op W⁻¹).le_opNorm (U x)).trans
      ((mul_le_mul k (by rwa [LinearIsometryEquiv.norm_map] : ‖U x‖ ≤ 1) (norm_nonneg _) p).trans_eq
        (mul_one _))
  have a := h.scalar p u small shift (by positivity)
  have eq (V : Rot E) : f (U*V) = beam ν B (V⁻¹ x) := by
    unfold f
    rw [mul_inv_rev,show (V⁻¹ * U⁻¹) (U x) = V⁻¹ (U⁻¹ (U x)) from rfl,
      show U⁻¹ (U x) = x from U.symm_apply_apply _]
  simp_rw [eq] at a
  change μ.mean (fun V => beam ν B (V⁻¹ x)) ≤ μ.mean f + 8*ε
  linarith only [a,mul_le_mul_of_nonneg_right s p]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A near maximizer of the smoothed energy has very little mass in the moving subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem spread_base (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 318810)⁻¹ ≤ δ) (ν : Law E) (V : Rot E) :
    law.mean (fun U => beam ν B (V⁻¹ (U⁻¹ x))) ≤
      law.mean (fun U => beam ν B (V⁻¹ (U⁻¹ (P.starProjection x)))) +
      (‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ) := by
  unfold beam
  rw [avg_switch,avg_switch law ν (fun U W => ‖B (W⁻¹ (V⁻¹ (U⁻¹ (P.starProjection x))))‖^2),← ν.mean_const (‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ),
    ← Law.mean_add]
  apply avg_mono
  intro W
  have n : ‖B*op W⁻¹*op V⁻¹‖ ≤ 1 := by
    have q := (norm_mul_le B (op W⁻¹)).trans
      (mul_le_mul nb (norm_op _) (norm_nonneg _) (by norm_num))
    exact (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul q (norm_op V⁻¹) (norm_nonneg _) (by norm_num))
  have a := mirror_split big h s dim p nx n dust
  rw [frame_right,frame_right,add_assoc] at a
  exact a

theorem spread_ceiling (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 318810)⁻¹ ≤ δ) (cp : μ.Compares H ε ε ε)
    (ep : 0 ≤ ε) (es : ε ≤ 1) (inside : ∀ i ∈ law.atoms, i.2⁻¹ ∈ H)
    (cap : ∀ y, beam ν B y ≤ a*‖y‖^2) :
    smoothBeam μ ν B x ≤ a*‖P.starProjection x‖^2 +
      ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ+8*ε := by
  refine le_trans (b := law.mean (fun U => smoothBeam μ ν B (U⁻¹ x))+8*ε) ?_ ?_
  · rw [← law.mean_const (8*ε),← Law.mean_add]
    refine le_trans (law.mean_const _).symm.le ?_
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (spread_move cp ep es ν nb nx (inside i hi)) (law.pos _ hi)
  apply add_le_add_left
  unfold smoothBeam
  rw [avg_switch]
  apply Law.mean_le
  intro V
  refine (spread_base big h s dim p nx nb dust ν V).trans ?_
  rw [add_assoc (a*_)]
  refine add_le_add_left ?_ _
  apply Law.mean_le
  intro U
  simpa only [LinearIsometryEquiv.norm_map] using cap (V⁻¹ (U⁻¹ (P.starProjection x)))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A common upper estimate for the orthogonal component at a high-energy vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E] [Nontrivial E]

structure SpreadData (law μ : Law E) (H : Finset (Rot E)) (P : Submodule ℝ E) (δ θ : ℝ) : Prop where
  dp : 0 < δ
  ds : δ ≤ 1/100
  tp : 0 < θ
  ts : θ ≤ 1/2
  td : θ ≤ δ
  root : 20*θ ≤ δ*δ^2
  compare : μ.Compares H θ θ θ
  letters : ∀ i ∈ law.atoms, i.2⁻¹ ∈ H
  design : ∃ (t : ℕ) (Q : Submodule ℝ E) (J K : E →L[ℝ] E),
    6000001 ≤ t ∧ MomentLaw law t Q J K ∧ ScalarList J K ∧ 8*finrank ℝ Q + 8 ≤ finrank ℝ E ∧
    P = forbidden J K Q ∧ dR E*(tower t 318810)⁻¹ ≤ θ

theorem SpreadData.peak (r : SpreadData law μ H P δ θ)
    (nb : ‖B‖ ≤ 1) (rate : 2*‖frame B‖^2+2*δ ≤ a)
    (cap : ∀ y, beam ν B y ≤ a*‖y‖^2)
    (nx : ‖x‖ = 1) (high : a-10*θ ≤ smoothBeam μ ν B x) :
    ‖Pᗮ.starProjection x‖ ≤ δ := by
  obtain ⟨t,Q,J,K,big,h,s,dim,p,dust⟩ := r.design
  have w := spread_ceiling big h s dim p nx.le nb dust r.compare r.tp.le
    (r.ts.trans (by norm_num)) r.letters cap
  have f := norm_sq_eq_add_norm_sq_starProjection x P
  rw [nx,one_pow] at f
  have u : 2*‖frame B‖^2+θ+δ ≤ a := by linarith only [r.td,rate]
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg ‖Pᗮ.starProjection x‖)
  have e : δ*‖Pᗮ.starProjection x‖^2 ≤ δ*δ^2 := by
    linarith only [w,v,high,congrArg (fun z => a*z) f,r.root,r.tp]
  exact le_of_sq_le_sq (le_of_mul_le_mul_left e r.dp) r.dp.le

theorem SpreadData.peak_at (r : SpreadData law μ H P δ θ)
    (nb : ‖B‖ ≤ 1) (rate : 2*‖frame B‖^2+2*δ ≤ a)
    (cap : ∀ y, beam ν B y ≤ a*‖y‖^2)
    (nx : ‖x‖ = 1) (high : a-2*θ ≤ smoothBeam μ ν B x) (u : U ∈ H) :
    ‖Pᗮ.starProjection (U x)‖ ≤ δ := by
  have l := spread_move r.compare r.tp.le (r.ts.trans (by norm_num)) ν nb nx.le u
  exact r.peak nb rate cap ((U.norm_map _).trans nx) (by linarith only [high,l])
end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Finite probability weights and averages of vector-valued functions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Pool (A : Type) where
  supp : Finset A
  weight : A → ℝ
  pos : ∀ a ∈ supp, 0 ≤ weight a
  total : ∑ a ∈ supp, weight a = 1

namespace Pool

def avg {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) (f : A → W) : W :=
  ∑ a ∈ p.supp, p.weight a • f a

variable (p : Pool A) {W : Type} [AddCommGroup W] [Module ℝ W]

theorem const (x : W) : p.avg (fun _ => x) = x := by
  rw [avg,← sum_smul,p.total,one_smul]

theorem add (f g : A → W) :
    p.avg (fun a => f a + g a) = p.avg f + p.avg g := by
  simp only [avg,smul_add,sum_add_distrib]

theorem sub (f g : A → W) :
    p.avg (fun a => f a - g a) = p.avg f - p.avg g := by
  simp only [avg,smul_sub,sum_sub_distrib]

theorem mul (r : ℝ) (f : A → ℝ) :
    p.avg (fun a => r*f a) = r*p.avg f := by
  simp only [avg,smul_eq_mul,mul_sum,mul_left_comm r]

theorem lin {U : Type} [AddCommGroup U] [Module ℝ U]
    (T : W →ₗ[ℝ] U) (f : A → W) : p.avg (fun a => T (f a)) = T (p.avg f) := by
  simp only [avg,map_sum,map_smul]

theorem left (f : A → V) (x : V) :
    p.avg (fun a => ⟪f a,x⟫) = ⟪p.avg f,x⟫ := by
  simp only [avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem right (x : V) (f : A → V) :
    p.avg (fun a => ⟪x,f a⟫) = ⟪x,p.avg f⟫ := by
  simp only [avg,inner_sum,real_inner_smul_right,smul_eq_mul]

theorem mono {f g : A → ℝ} (h : ∀ a ∈ p.supp, f a ≤ g a) :
    p.avg f ≤ p.avg g := by
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.pos a ha)

theorem bound {f : A → ℝ} {r : ℝ} (h : ∀ a ∈ p.supp, f a ≤ r) :
    p.avg f ≤ r := (p.mono h).trans_eq (p.const r)

theorem witness {f : A → ℝ} {r : ℝ} (h : r < p.avg f) :
    ∃ a ∈ p.supp, r < f a := by
  by_contra! fail
  exact h.not_ge (p.bound fail)

theorem swap (q : Pool B) (f : A → B → ℝ) :
    p.avg (fun a => q.avg (f a)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  simp only [avg,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Independent finite sampling. Each step adds one new draw on the right. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Pool

def pair (p : Pool A) (q : Pool B) : Pool (A × B) where
  supp := p.supp ×ˢ q.supp
  weight z := p.weight z.1 * q.weight z.2
  pos z hz := mul_nonneg (p.pos _ (mem_product.mp hz).1) (q.pos _ (mem_product.mp hz).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum,q.total,mul_one,p.total]

def single : Pool Unit where
  supp := {()}
  weight _ := 1
  pos _ _ := zero_le_one
  total := by simp

theorem avg_pair {W : Type} [AddCommGroup W] [Module ℝ W]
    (p : Pool A) (q : Pool B) (f : A × B → W) :
    (p.pair q).avg f = p.avg (fun a => q.avg (fun b => f (a,b))) := by
  simp only [avg,pair,sum_product,smul_sum,mul_smul]

theorem avg_single {W : Type} [AddCommGroup W] [Module ℝ W] (f : Unit → W) :
    single.avg f = f () := by simp [single,avg]

theorem orthogonal (p : Pool A) (x : V) (f : A → V) (h : p.avg f = 0) :
    p.avg (fun a => ‖x + f a‖^2) = ‖x‖^2 + p.avg (fun a => ‖f a‖^2) := by
  simp only [norm_add_sq_real,p.add,p.mul,p.right,h,inner_zero_right,mul_zero,p.const]
  ring

theorem centered (p : Pool A) (f : A → V) :
    p.avg (fun a => f a - p.avg f) = 0 := by rw [p.sub,p.const,sub_self]

theorem variance (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) = p.avg (fun a => ‖f a‖^2) - ‖p.avg f‖^2 := by
  have e := p.orthogonal (p.avg f) _ (p.centered f)
  simp only [add_sub_cancel] at e
  linarith

theorem variance_le (p : Pool A) (f : A → V) :
    p.avg (fun a => ‖f a - p.avg f‖^2) ≤ p.avg (fun a => ‖f a‖^2) := by
  rw [p.variance]
  exact sub_le_self _ (sq_nonneg _)

end Pool

def Batch (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Batch A n × A

def Pool.batch (p : Pool A) : (n : ℕ) → Pool (Batch A n)
  | 0 => Pool.single
  | n+1 => (p.batch n).pair p

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem draw_zero (p : Pool A) (f : Batch A 0 → W) :
    (p.batch 0).avg f = f () := Pool.avg_single f

theorem draw_succ (p : Pool A) (n : ℕ) (f : Batch A (n+1) → W) :
    (p.batch (n+1)).avg f =
      (p.batch n).avg (fun x => p.avg (fun a => f (x,a))) := Pool.avg_pair _ _ _

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Center finite samples of orthogonal operators. Both sums and adjoint sums have zero cross terms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem Pool.apply (p : Pool A) (D : A → V →L[ℝ] V) (x : V) :
    p.avg (fun a => D a x) = (p.avg D) x := by
  simp only [avg,sum_apply,smul_apply]

theorem Pool.star (p : Pool A) (D : A → V →L[ℝ] V) :
    p.avg (fun a => adjoint (D a)) = adjoint (p.avg D) := by
  simp only [avg,map_sum,map_smulₛₗ,starRingEnd_apply,star_trivial]

structure Centered (p : Pool A) (D : A → V →L[ℝ] V) : Prop where
  vanish : p.avg D = 0
  bound : ∀ a ∈ p.supp, ‖D a‖ ≤ 2

omit [FiniteDimensional ℝ V] in
theorem Centered.on_vec (h : Centered p D) (x : V) : p.avg (fun a => D a x) = 0 := by
  rw [p.apply,h.vanish,zero_apply]

theorem Centered.star (h : Centered p D) : Centered p (fun a => adjoint (D a)) where
  vanish := by rw [p.star,h.vanish,map_zero]
  bound a ha := (adjoint.norm_map _).trans_le (h.bound a ha)

def acc (D : A → V →L[ℝ] V) : (n : ℕ) → Batch A n → V →L[ℝ] V
  | 0, _ => 0
  | n+1, y => acc D n y.1 + D y.2

theorem acc_star (D : A → V →L[ℝ] V) (n : ℕ) (z : Batch A n) :
    adjoint (acc D n z) = acc (fun a => adjoint (D a)) n z := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc,map_add,ih]

omit [FiniteDimensional ℝ V] in
theorem Centered.second (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) =
      n*p.avg (fun a => ‖D a x‖^2) := by
  induction n with
  | zero => simp [draw_zero,acc]
  | succ n ih =>
    rw [draw_succ]
    simp only [acc,add_apply,p.orthogonal _ _ (h.on_vec x),Pool.add,Pool.const,
      ih,Nat.cast_succ,add_mul,one_mul]

omit [FiniteDimensional ℝ V] in
theorem Centered.second_le (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc D n b x‖^2) ≤ 4*n*‖x‖^2 := by
  rw [h.second,mul_comm (4:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine p.bound fun a ha => ?_
  have e := ((D a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.bound a ha) (norm_nonneg x))
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! One step for the fourth moment. The mixed terms with a single centered operator vanish before the other terms are bounded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem twice_dot (x y : V) : 2*⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := norm_sub_sq_real x y
  linarith only [h,sq_nonneg ‖x-y‖]

omit [FiniteDimensional ℝ V] in
theorem three_square (x y z : V) :
    ‖x+y+z‖^2 ≤ 4*‖x‖^2 + 4*‖y‖^2 + 2*‖z‖^2 := by
  have a := twice_dot x y
  have b := twice_dot (x+y) z
  rw [norm_add_sq_real] at b
  rw [norm_add_sq_real,norm_add_sq_real]
  linarith only [a,b]

def gramVec (B : V →L[ℝ] V) (x : V) := adjoint B (B x)

theorem gram_step (B Y : V →L[ℝ] V) (x : V) :
    ‖gramVec (B+Y) x‖^2 ≤
      (‖gramVec B x‖^2 + 2*⟪gramVec B x,adjoint B (Y x)⟫ +
        2*⟪gramVec B x,adjoint Y (B x)⟫) +
      (‖B x‖^2 + ‖B (gramVec Y x)‖^2 +
        4*‖adjoint B (Y x)‖^2 + 4*‖adjoint Y (B x)‖^2 + 2*‖gramVec Y x‖^2) := by
  let c := adjoint B (Y x)
  let u := adjoint Y (B x)
  have e : gramVec (B+Y) x = gramVec B x + (c+u+gramVec Y x) := by
    simp only [gramVec,c,u,map_add,add_apply]
    abel
  have h : 2*⟪gramVec B x,gramVec Y x⟫ ≤ ‖B x‖^2 + ‖B (gramVec Y x)‖^2 := by
    rw [gramVec,adjoint_inner_left]
    exact twice_dot _ _
  rw [e,norm_add_sq_real,inner_add_right,inner_add_right]
  dsimp [c,u]
  linarith only [h,three_square (adjoint B (Y x)) (adjoint Y (B x)) (gramVec Y x)]

theorem Centered.step (h : Centered p D) (B : V →L[ℝ] V) (x : V) :
    p.avg (fun a => ‖gramVec (B+D a) x‖^2) ≤
      ‖gramVec B x‖^2 + p.avg (fun a =>
        ‖B x‖^2 + ‖B (gramVec (D a) x)‖^2 +
        4*‖adjoint B (D a x)‖^2 + 4*‖adjoint (D a) (B x)‖^2 + 2*‖gramVec (D a) x‖^2) := by
  refine (p.mono (fun a _ => gram_step B (D a) x)).trans_eq ?_
  rw [p.add,p.add,p.add,p.const,p.mul,p.mul,p.right,p.right]
  have v : p.avg (fun a => adjoint B (D a x)) = 0 := by
    exact (p.lin (adjoint B).toLinearMap (fun a => D a x)).trans (by rw [h.on_vec,map_zero])
  rw [v,h.star.on_vec,inner_zero_right]
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The fourth moment is controlled uniformly in the dimension by the second moments of the sum and its adjoint. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem cut_four {U : V →L[ℝ] V} (h : ‖U‖ ≤ 2) (x : V) :
    ‖U x‖^2 ≤ 4*‖x‖^2 := by
  have e := (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq (by ring)

theorem Centered.extra (h : Centered p D) (x : V) (n : ℕ) {a : A} (ha : a ∈ p.supp) :
    (p.batch n).avg (fun b =>
        ‖acc D n b x‖^2 + ‖acc D n b (gramVec (D a) x)‖^2 +
        4*‖adjoint (acc D n b) (D a x)‖^2 +
        4*‖adjoint (D a) (acc D n b x)‖^2 + 2*‖gramVec (D a) x‖^2) ≤
      (196*n+32)*‖x‖^2 := by
  have r := cut_four (h.bound a ha) x
  have v : ‖gramVec (D a) x‖^2 ≤ 16*‖x‖^2 := by
    unfold gramVec
    linarith only [cut_four (h.star.bound a ha) (D a x),r]
  have m : (p.batch n).avg (fun b => ‖adjoint (D a) (acc D n b x)‖^2) ≤
      4*(4*n*‖x‖^2) := by
    refine ((p.batch n).mono (fun b _ => cut_four (h.star.bound a ha) (acc D n b x))).trans ?_
    rw [Pool.mul]
    exact mul_le_mul_of_nonneg_left (h.second_le x n) (by norm_num)
  rw [Pool.add,Pool.add,Pool.add,Pool.add,Pool.const,Pool.mul,Pool.mul]
  simp only [acc_star]
  linarith only [h.second_le x n,h.second_le (gramVec (D a) x) n,
    h.star.second_le (D a x) n,m,v,
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem Centered.fourth (h : Centered p D) (x : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖gramVec (acc D n b) x‖^2) ≤ 100*n^2*‖x‖^2 := by
  induction n with
  | zero => simp [draw_zero,gramVec,acc]
  | succ n ih =>
    rw [draw_succ]
    refine ((p.batch n).mono (fun b _ => h.step (acc D n b) x)).trans ?_
    rw [Pool.add,Pool.swap (p.batch n) p]
    refine (add_le_add ih (p.bound (fun a ha => h.extra x n ha))).trans ?_
    rw [Nat.cast_succ]
    linarith only [sq_nonneg ‖x‖,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖x‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Uniform labels, their variance and the lower variance forced by separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Pool

variable {s : Finset A}

def uniform (h : s.Nonempty) : Pool A where
  supp := s
  weight _ := (s.card : ℝ)⁻¹
  pos _ _ := by positivity
  total := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne')

theorem scalar (h : s.Nonempty) (f : A → ℝ) :
    (uniform h).avg f = 𝔼 i ∈ s, f i := by
  rw [expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
  rfl

theorem size (p : Pool A) (f : A → V) :
    ‖p.avg f‖^2 ≤ p.avg (fun i => ‖f i‖^2) := by
  rw [← sub_nonneg,← p.variance]
  exact (p.const (0:ℝ)).ge.trans (p.mono fun _ _ => sq_nonneg _)

theorem sub_size (p : Pool A) (f : A → V) {r : ℝ}
    (le : ∀ a ∈ p.supp, ‖f a‖^2 ≤ r) {a : A} (ha : a ∈ p.supp) :
    ‖f a - p.avg f‖^2 ≤ 4*r := by
  have b := (p.size f).trans (p.bound le)
  have h := norm_sub_sq_real (f a) (p.avg f)
  have g := norm_add_sq_real (f a) (p.avg f)
  linarith only [b,h,g,le _ ha,sq_nonneg ‖f a + p.avg f‖]

theorem spread {f : A → V} (h : s.Nonempty) (many : 3 ≤ s.card) {r : ℝ} (pos : 0 < r)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖f i-f j‖^2) :
    r/8 ≤ (uniform h).avg (fun i => ‖f i-(uniform h).avg f‖^2) := by
  classical
  by_contra! low
  rw [scalar] at low
  have hh : r/8 = (r/4)/2 := by ring
  rw [hh] at low
  obtain ⟨b,sub,k,z⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) low.le
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < b.card by omega)
  let v := (uniform h).avg f
  have d : ‖f i-f j‖^2 ≤ 2*‖f i-v‖^2 + 2*‖f j-v‖^2 := by
    rw [← sub_sub_sub_cancel_right (f i) (f j) v,norm_sub_sq_real]
    linarith only [norm_add_sq_real (f i-v) (f j-v),sq_nonneg ‖(f i-v)+(f j-v)‖]
  exact (sep i (sub hi) j (sub hj) ne).not_ge
    (d.trans (by linarith only [z _ hi,z _ hj]))

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A quadratic score whose average on a fibre is bounded by its squared barycentre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem predict (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V) :
    p.avg (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) ≤ ‖L (p.avg x-v)‖^2 := by
  let w := z-L v
  have h : (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) =
      (fun i => 2*⟪w,L (x i-v)⟫ - ‖w‖^2) := by
    funext i
    rw [show L (x i)-z = L (x i-v)-w by rw [map_sub]; unfold w; abel,
      norm_sub_sq_real,real_inner_comm]
    ring
  rw [h,p.sub,p.mul,p.const,p.right]
  have e : p.avg (fun i => L (x i-v)) = L (p.avg x-v) := by
    change p.avg (fun i => L.toLinearMap (x i-v)) = _
    rw [p.lin,p.sub,p.const]
    rfl
  rw [e]
  linarith only [twice_dot w (L (p.avg x-v))]

def score (P : ℝ) (v : V) (L : V →L[ℝ] V) (x z : V) : ℝ :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) +
    2*P*(‖L (x-v)‖^2 - ‖L x-z‖^2) - ‖gramVec L (x-v)‖^2

theorem fibre_score (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V)
    {P : ℝ} (hP : 0 ≤ P) :
    p.avg (fun i => score P v L (x i) z) ≤ P^2*‖p.avg x‖^2 := by
  let y := fun i => x i-v
  have e : p.avg y = p.avg x-v := by rw [show y = (fun i => x i-v) from rfl,p.sub,p.const]
  have u : p.avg (fun i => gramVec L (y i)) = gramVec L (p.avg x-v) := by
    change p.avg (fun i => (adjoint L).toLinearMap (L.toLinearMap (y i))) = _
    rw [p.lin,p.lin,e]
    rfl
  have b := p.size (fun i => gramVec L (y i))
  rw [u] at b
  have c := twice_dot (P • (p.avg x-v)) (gramVec L (p.avg x-v))
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg hP,mul_pow,gramVec,
    adjoint_inner_right,real_inner_self_eq_norm_sq] at c
  have d := mul_le_mul_of_nonneg_left (predict p x v z L) (show 0 ≤ 2*P by positivity)
  have a := congrArg (fun r : ℝ => P^2*r) (norm_add_sq_real v (p.avg x-v))
  rw [add_sub_cancel] at a
  unfold score
  rw [p.sub,p.add,p.mul,p.add,p.const,p.mul,p.right,p.sub,p.const,p.mul]
  unfold y at b
  unfold gramVec at *
  linarith only [a,b,c,d]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
