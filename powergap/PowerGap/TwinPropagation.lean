/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OffLineFourth
public import PowerGap.PulseArithmetic

/-! An off-line column yields another word with a large entry on two orthogonal field lines. -/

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

open Submodule
variable {h B : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t : ℕ}

def StrongEntry (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (B : ℝ) (Y : Rot E) :=
  ∃ p w : E, LinePair J K Q p w ∧ B^5 * ‖offset Y‖^5 ≤ |⟪offset Y p,w⟫|^4

def StrongColumn (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (B : ℝ) (Y : Rot E) :=
  ∃ x : E, fieldLine J K x ≤ Qᗮ ∧ ‖x‖ = 1 ∧ B^5 * ‖offset Y‖^5 ≤ ‖offLine J K (offset Y) x‖^4

theorem StrongEntry.column (v : StrongEntry J K Q B Y) : StrongColumn J K Q B Y := by
  obtain ⟨x,z,e,l⟩ := v
  refine ⟨x,e.first,e.left,l.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 4)⟩
  have p : z ∈ (fieldLine J K x)ᗮ := perp_symmetry e.apart (fieldLine_self _ _ _)
  have i := inner_estimate (offLine J K (offset Y) x) e.right.le
  rwa [offLine,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr p] at i

structure PulseData (μ : Law E) (t : ℕ) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (B : ℝ) : Prop where
  scalar : ScalarList J K
  moment : MomentLaw μ t Q J K
  order : 4 ≤ momentOrder t (finrank ℝ E)
  dim : 12*(finrank ℝ Q + 20) < finrank ℝ E
  base : 32 ≤ B
  large : (finrank ℝ E : ℝ)*(52*((finrank ℝ E:ℝ)^2+1)^4+2) < B^2

theorem PulseData.propagate (p : PulseData μ t Q J K B)
    (a : 0 < ‖offset Y‖) (b : ‖offset Y‖ ≤ 1)
    (e : 8*(dR E)^6*(tower t 1164810)⁻¹ ≤ ‖offset Y‖^6)
    (v : StrongColumn J K Q B Y) :
    ∃ r ∈ μ.atoms, ∃ s ∈ μ.atoms, ‖offset Y‖^3 ≤ ‖offset (pulse Y r.2 s.2)‖ ∧
      ‖offset (pulse Y r.2 s.2)‖ ≤ 2*‖offset Y‖^2 ∧ StrongEntry J K Q B (pulse Y r.2 s.2) := by
  obtain ⟨x,f,n,w⟩ := v
  let q := ‖offLine J K (offset Y) x‖^2 / B
  obtain ⟨g,j,i⟩ := pulse_scale p.base a b w (show q = _ from rfl)
  have z : ∃ r ∈ μ.atoms, ∃ s ∈ μ.atoms,
      ¬OnPairs J K Q (offset (pulse Y r.2 s.2)) q := by
    by_contra! m
    have l := offLine_fourth p.scalar f n le_rfl b g p.moment p.order p.dim e m
    exact pulse_contradiction a p.base w i l p.large
  obtain ⟨r,hr,s,hs,y⟩ := z
  unfold OnPairs at y
  push Not at y
  obtain ⟨u,z,m,l⟩ := y
  have k := (pulse_bounds (Y := Y) le_rfl r.2 s.2).1
  have t₁ := (inner_estimate (offset (pulse Y r.2 s.2) u) m.right.le).trans
    ((offset (pulse Y r.2 s.2)).le_opNorm _)
  rw [m.left,mul_one] at t₁
  have t₂ : 0 < B := by linarith only [p.base]
  refine ⟨r,hr,s,hs,g.trans (l.le.trans t₁),k,u,z,m,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 5)
    (by positivity)).trans (j.trans (pow_le_pow_left₀ ((by positivity : 0 ≤ ‖offset Y‖^3).trans g) l.le 4))

end Sketch
end BGT.Gap.Power.Rotations
