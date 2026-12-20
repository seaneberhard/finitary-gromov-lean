/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadAverage

/-! A common upper estimate for the orthogonal component at a high-energy vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
    P = forbidden J K Q ∧ dR E*(tower t 1164810)⁻¹ ≤ θ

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
end BGT.Gap.Power.Rotations
