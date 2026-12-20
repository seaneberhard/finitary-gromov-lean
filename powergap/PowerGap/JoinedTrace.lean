/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JoinedWeight

/-! The derivative of an alternating trace is linear in its skew direction, so its weighted sum has the same trace bound as one direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

def insertLinear (X Y B : E →L[ℝ] E) (k : ℕ) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun H := tau (B*insertions X Y H k)
  map_add' H G := by
    simp only [insertions,insertTerm,mul_add,add_mul,add_sub_add_comm,sum_add_distrib,map_add]
  map_smul' c H := by
    simp only [insertions,insertTerm,mul_smul_comm,smul_mul_assoc,← smul_sub,
      ← Finset.smul_sum,map_smul,RingHom.id_apply]

variable [Nontrivial E]

theorem joined_trace (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (spun Z U) k)) := by
  refine ⟨fun i j U => tau (B*insertions X (spun Z U) (H i j) k),
    fun i j => (h i j).trace big dim x z b k,fun U => ?_⟩
  have t₀ := (l U).insert x (spun_small z U) b k
  change |insertLinear X (spun Z U) B k _| ≤ _ at t₀
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm (A _ _ U)] at t₀
  exact t₀

end Sketch
end BGT.Gap.Power.Rotations
