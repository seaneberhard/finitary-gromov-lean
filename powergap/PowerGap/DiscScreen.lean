/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkStrong
public import PowerGap.ScreenRead

/-! A pair of screened tests at the longer length gives both the short recursions and a certificate for squared trace energy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

structure Certified (N M L L₂ : ℕ) (δ : ℝ) (A B : MomentGrid) : Prop where
  early : StepMeets L δ A B
  reverse : StepMeets L δ B A
  light : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (J : E →L[ℝ] E) (V : Rot E), MixedStart A true → MixedStart B false →
      (∀ i, A 0 i = traces J V i) → Strong N M L₂ V

theorem certify {L₂ : ℕ} (w : Window N M₀ L h ε) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Z‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Z) (c : Commute J (op U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U)
    (r : GoodTrace N η (screen P (units4 J K)) Z X U⁻¹) (e : η ≤ tol)
    (cost : (L:ℝ)*ε ≤ 1) (fee : η+96*((L:ℝ)*ε) ≤ δ) (small : 2*δ ≤ 1/1000)
    (fee₂ : (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (L₂:ℝ)) :
    Certified N M₀ L L₂ (2*δ) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  have j := scalar_skew (scalar_cases s).1
  have b := commute_adj c j
  rw [adj_op_inv] at b
  have le := w.short.trans w.long
  have v' : GoodTrace L η (screen P (units4 J K)) X Z U :=
    fun _ a i => v.partial (a.trans le) i le
  have r' : GoodTrace L η (screen P (units4 J K)) Z X U⁻¹ :=
    fun _ a i => r.partial (a.trans le) i le
  have g := screened_meets s p t ep x y cx (commute_spun c j cy) v' cost fee
  have z := screened_meets s p t ep y x cy (commute_spun b j cx) r' cost fee
  rw [← moments_spin s c Z (spun X U⁻¹),← moments_spin s c (spun X U⁻¹) Z,spun_cancel] at z
  refine ⟨g,z,?_⟩
  intro E' _ _ _ _ J' V' a d f
  exact w.strong (moments_bound s x (spun_small y U)) (moments_bound s (spun_small y U) x)
    a d f (orders_cost w.length p t ep s x y cx cy c v r e) (tiny_of_step g z small a d f) fee₂

end Disc

end Sketch
end BGT.Gap.Power.Rotations
