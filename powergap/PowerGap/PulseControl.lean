/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseIteration
public import PowerGap.PulseDigits
public import PowerGap.LocalRigidity

/-! A packing cap for longer words controls every good column of a short small displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t j n m k L : ℕ} {B ζ H δ r : ℝ}
  [DecidableEq (Rot E)] {D : Finset (Rot E)}

structure PulseCut (t d w j k m n : ℕ) (B ζ H δ : ℝ) : Prop where
  pos : 0 < ζ
  range : ζ ≤ H
  unit : H ≤ 1
  steps : 1 ≤ 2^j * H
  delta : 0 ≤ δ
  finest : 2*δ ≤ ζ^6
  loss : 8*(d:ℝ)^6*(tower t 1164810)⁻¹ ≤ ζ^6
  error : (d:ℝ)^8*(tower t 1164810)⁻¹ ≤ ζ^3
  fourth : 16*(d:ℝ)^2 < B^5
  digits : (4*((k*m:ℕ):ℝ)^2)^2 * H ≤ 1
  dim : 4*w + 8 + 8*n ≤ d
  rank : 2*k ≤ n^2

variable [Nontrivial E]

theorem no_strong_entry (p : PulseData μ t Q J K B)
    (g : PulseCut t (finrank ℝ E) (finrank ℝ Q) j k m n B ζ H δ)
    (one : 1 ∈ D) (cap : SmallPacking D k m δ)
    (word : ∀ z ∈ μ.atoms, z.2⁻¹ * Y * (z.2⁻¹)⁻¹ ∈ D)
    (l : ζ^3 ≤ ‖offset Y‖) (h : ‖offset Y‖ ≤ H) :
    ¬StrongEntry J K Q B Y := by
  rintro ⟨x,z,a,v⟩
  have zp := g.pos
  have u := (show 0 < ζ^3 by positivity).trans_le l
  have i : dR E^8 * (tower t 1164810)⁻¹ ≤ (√‖offset Y‖)^2 := by
    rw [Real.sq_sqrt u.le]
    exact g.error.trans l
  have b := local_rigidity p.moment p.order p.scalar g.dim g.rank i (sqrt_nonneg _) le_rfl
    one cap g.delta word u
    (pulse_digit_room zp l h g.unit g.finest g.digits)
  exact (pulse_digit_max u (h.trans g.unit) (dR_nonneg E) g.fourth).not_ge
    (v.trans (pow_le_pow_left₀ (abs_nonneg _) (b _ _ a) 4))

def GoodColumns (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (A : E →L[ℝ] E) (r : ℝ) :=
  ∀ x : E, fieldLine J K x ≤ Qᗮ → ‖x‖ = 1 → ‖offLine J K A x‖ ≤ r

theorem PulseData.control (p : PulseData μ t Q J K B)
    (g : PulseCut t (finrank ℝ E) (finrank ℝ Q) j k m n B ζ H δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (cap : SmallPacking (D^(3*(16^(j+1)*L))) k m δ)
    (w : ∀ r ∈ μ.atoms, r.2 ∈ D^L) (y : Y ∈ D^L)
    (l : ζ ≤ ‖offset Y‖) (h : ‖offset Y‖ ≤ 1/4)
    (b : B^5 * ‖offset Y‖ ≤ r^4) (rp : 0 ≤ r) :
    GoodColumns J K Q (offset Y) (r*‖offset Y‖) := by
  intro x f u
  by_contra! j₀
  have v : StrongColumn J K Q B Y := by
    refine ⟨x,f,u,le_trans ?_ (pow_le_pow_left₀ (by positivity) j₀.le 4)⟩
    rw [mul_pow,pow_succ ‖offset Y‖ 4,← mul_assoc]
    convert mul_le_mul_of_nonneg_right b (show 0 ≤ ‖offset Y‖^4 by positivity) using 1
    ring
  obtain ⟨V,i,a,c,z⟩ := p.iterate one sym g.pos g.range g.loss j
    ((show ‖offset Y‖ ≤ 1 by linarith only [h]).trans g.steps) h l w y v
  refine no_strong_entry p g (one_mem_pow one) cap ?_ a c z
  intro s hs
  have q : L ≤ 16^(j+1)*L := Nat.le_mul_of_pos_left L (by positivity)
  have o := pow_subset_pow_right one q (w s hs)
  have t₁ := mul_mem_mul (mul_mem_mul (word_inv sym o) i) (word_inv sym (word_inv sym o))
  rw [← pow_add,← pow_add] at t₁
  exact pow_subset_pow_right one (by omega) t₁

end Sketch
end BGT.Gap.Power.Rotations
