/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeAction
public import PowerGap.FlatTest

/-! A short list of words testing commutation with every letter in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open TensorProduct
variable [Nontrivial E]

theorem probe_conjugacy {μ : ℝ} (one : 1 ∈ C)
    (pos : 0 ≤ δ) (mp : 1 ≤ m) (many : 4*(finrank ℝ E : ℝ)^2 < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ E : ℝ)^2 < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ E:ℝ)^2*2^2) +
       (finrank ℝ E:ℝ)^2*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (U : Rot E) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖op V*op U-op U*op V‖ ≤ ε) →
      ∀ V ∈ C, ‖op V*op U-op U*op V‖ ≤ (2*a+μ+2*j*ε)*√(finrank ℝ E:ℝ) := by
  have d : (finrank ℝ (E ⊗[ℝ] E) : ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [finrank_tensorProduct,Nat.cast_mul,sq]
  have pd : 0 < finrank ℝ (E ⊗[ℝ] E) := by
    rw [finrank_tensorProduct]
    exact Nat.mul_pos finrank_pos finrank_pos
  let := finrank_pos_iff.mp pd
  rw [← d] at many more en
  obtain ⟨s,sub,card,p⟩ := probe_action adRot one pos mp many pp more ap en
  refine ⟨s,sub,card,?_⟩
  intro U ε ep h V v
  have near (W : Rot E) (w : W ∈ s) :
      ‖adRot W (vec (op U))-vec (op U)‖ ≤ √(finrank ℝ E:ℝ)*ε := by
    rw [ad_vec,← vec_sub]
    exact vec_small ((probe_comm_eq U W).trans_le (h W w))
  have e := p (vec (op U)) _ (by positivity) near V v
  rw [ad_vec,← vec_sub] at e
  have b := vec_small (norm_op U)
  rw [mul_one] at b
  rw [← probe_comm_eq]
  refine ((norm_lt_vec _).trans e).trans ?_
  exact (add_le_add_left (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 2*a+μ)) _).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
