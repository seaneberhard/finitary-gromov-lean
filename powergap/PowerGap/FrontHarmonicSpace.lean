/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOneRecord

/-! Every unit vector of a small supported harmonic pair space has a short rank approximation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}

omit [Finite I] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem matrix_fee (a : 120000000 ≤ t) (size : n ≤ t^31499700) :
    (t^27187998+3)*n ≤ t^58687700 := by
  have tp : 0 < t := by omega
  have c := pow_pos tp 27187998
  have h : t^27187998+3 ≤ t^27187999 := by
    rw [pow_succ' _ 27187998]
    have l := Nat.mul_le_mul_right (t^27187998) (by omega : 4 ≤ t)
    omega
  rw [show 58687700 = 27187999 + 31499700 + 1 by decide, pow_succ]
  exact ((Nat.mul_le_mul h size).trans (pow_add _ _ _).symm.le).trans
    (Nat.le_mul_of_pos_right _ tp)

theorem Selected.matrix_space (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^31499700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (x : E ⊗[ℝ] E) (hx : x ∈ L₀) (n : ‖x‖ ≤ 1)
    (harm : PairHarmonic J K x) (supp : Pᗮ.starProjection * mat x = mat x) :
    ApproxRank (mat x) (t^31500000) (9*(power t 11200000)⁻¹) := by
  have h := z.room.2.1
  have a := (rank_range (k:=k) z.big h.le d.step.le).1
  have b := le_mul_of_one_le_right h.le (one_le_pow₀ (tower_one t 22830000) (n:=k))
  have r := b.trans a
  have g := mul_le_mul_of_nonneg_right (z.test_room.1) (h.le.trans r)
  have chance : ((2:ℝ)^(t^27187998))⁻¹+2*σ ≤ testScale t*rankTime t k η i := by
    have l := z.low
    unfold tower at l
    linarith only [l, r, h, g, fee]
  obtain ⟨v,sub,m⟩ := fix_matrix near sp d.sub.2.1 chance (matrix_fee z.big small) hx n
  exact d.harmonic z le_rfl stop sub (by rwa [vec_mat]) m (by rwa [vec_mat]) supp


end Front
end BGT.Gap.Power.Rotations
