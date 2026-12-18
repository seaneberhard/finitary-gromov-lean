/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceRows
public import PowerGap.ResonantList

/-! The detector evaluated on relative products has controlled row degree and exponentially suppresses every short resonance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

variable {H Q N m t : ℕ} {ε a θ : ℝ} {D : Finset (Rot E)}

structure Screen (B : Type) [Fintype B] (Q H N m t : ℕ) (ε a : ℝ) where
  f : Interpolator Q m H (weight N) (Fin (width t))
  p : Fin (8*N) → Fin (width t) → B
  good : Adequate (Fin Q × Bool) p
  i : Fin (width t)
  count : 0 < N
  low : 64*width t*ε^2 ≤ 1
  room : weight N * (m * (width t * (((128*Q:ℕ):ℝ)*(32/H)))) ≤ a
  pos : 0 ≤ a
  half : a ≤ 1/2
  long : 0 < H

variable [Nontrivial E] {I : Type} {W : Submodule ℝ (I → ℝ)}

def Resonance (J : E →L[ℝ] E) (Q : ℕ) (V : Rot E) : Prop :=
  ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)

theorem Screen.matrix (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (unit : (1 : I → ℝ) ∈ W) (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(orderDegree N t Q m)) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ 2) ∧
      (∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) → |T i j| ≤ a^N) := by
  have : Nonempty (Labels E) := by
    apply Fintype.card_pos_iff.mp
    rw [labels_card]
    exact Nat.mul_pos finrank_pos (by decide)
  choose z phase diag using fun i j => choose_phases s (safe i j).central
  refine ⟨fun i j => detector w.f w.p w.i (z i j),?_,?_,?_,?_⟩
  · intro i
    exact detector_degree _ _ _ (relative_powers unit rows (f i) (phase i))
  · intro i
    change detector w.f w.p w.i (z i i) = 1
    rw [diag i i (inv_mul_cancel _)]
    exact detector_one _ _ _
  · intro i j
    exact detector_bound _ _ _ w.count _ (phase i j).unit
  intro i j e hit
  obtain ⟨r,lo,hi,mom⟩ := first_order s b (safe i j) w.long en tiny (phase i j)
    (thin i j e) hit
  exact detector_small _ _ _ w.count w.pos w.half w.long w.good lo hi mom w.low w.room

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
