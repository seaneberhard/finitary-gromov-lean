/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarProbeFit

/-! An approximate sum of a small scalar and a small skew map remains negligible when low-rank and small operator errors are added. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 600001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

variable [Nontrivial F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

theorem Selected.approx (h : Selected big k u B ν x M T) (w : ‖vec D‖ ≤ 1)
    (z : ‖vec X‖ ≤ 6) (m : probeSq (kept ν t x M T) X ≤ invPower t 1340)
    (e : RankError (D-X) (2*t^297100) (invPower t 300000)) :
    probeSq (kept ν t x M T) D ≤ invPower t 1339 := by
  obtain ⟨P,Y,d,r,c⟩ := e
  let H := D-X-Y
  have a := probe_vec_cut big h.family.dim w c
  have y : ‖vec Y‖ ≤ 8 := by
    rw [vec_add] at a
    have l := norm_sub_le (vec Y+vec X) (vec X)
    rw [add_sub_cancel_right] at l
    linarith only [a,z,l]
  have low := h.probe_low (Q := P) (by omega) r y
  have tiny : probeSq (kept ν t x M T) H ≤ invPower t 1341 := h.probe_tiny c
  have p := probe_add h.smooth.cont h.smooth.bound X (Y+H)
  have q := probe_add h.smooth.cont h.smooth.bound Y H
  rw [show X+(Y+H) = D by unfold H; abel] at p
  linarith only [m,low,tiny,p,q,invPower_mono big (by decide : 1340 ≤ 1341),
    invPower_gain big (by decide : 1339 < 1340) (by norm_num : (10:ℝ) ≤ 600001)]

theorem Selected.symm (h : Selected big k u B ν x M T) (w : ‖vec D‖ ≤ 1)
    (e : RankError (D-s • 1) (2*t^297100) (invPower t 300000)) :
    probeSq (kept ν t x M T) D ≤ invPower t 1339 := by
  obtain ⟨a,b⟩ := probe_scalar_hs big h.family.rank h.family.dim w e
  refine h.approx w a ?_ e
  simpa only [add_zero] using h.probe_fitted
    (show adjoint (0 : F →L[ℝ] F) = -0 by simp)
    (by rw [norm_zero]; exact (invPower_pos big _).le) b
    (by rw [add_zero]; exact a.trans (by norm_num))

theorem Selected.skew (h : Selected big k u B ν x M T) (w : ‖vec D‖ ≤ 1)
    (sk : adjoint D = -D) :
    probeSq (kept ν t x M T) D ≤ invPower t 1339 := by
  have room : 1 ≤ power t 297100*(invPower t 140000)^2 := by
    rw [invPower_pow,invPower,← div_eq_mul_inv,one_le_div (power_pos big _)]
    exact power_mono big (by decide)
  obtain ⟨X,p,b,m,e⟩ := compress_skew (r := t^297100) sk w (invPower_pos big 140000) room
  refine h.approx w (m.trans (by norm_num)) ?_ (e.relax le_rfl (invPower_pos big _).le)
  simpa only [zero_smul,zero_add] using h.probe_fitted p b
    (show |(0:ℝ)| ≤ invPower t 140000 by rw [abs_zero]; exact (invPower_pos big _).le)
    (by rw [zero_smul,zero_add]; exact m.trans (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
