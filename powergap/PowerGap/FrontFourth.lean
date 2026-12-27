/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSquare

/-! Taking fourth powers on a small cell expands all distances by at least two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

def boost (Z X : Rot E) := ((Z⁻¹*X)^2)^2

theorem expand (a : ‖op X-op Z‖ ≤ 1/2000) (b : ‖op Y-op Z‖ ≤ 1/2000) :
    2*‖op X-op Y‖ ≤ ‖op (boost Z X)-op (boost Z Y)‖ := by
  rw [← move_left] at a b
  have c := square_dist _ a
  have d := square_dist _ b
  have e := large_square (a.trans (by norm_num)) (b.trans (by norm_num))
  have f := large_square (c.trans (by norm_num)) (d.trans (by norm_num))
  rw [left_eq] at e
  unfold boost
  linarith only [e,f,norm_nonneg (op X-op Y)]

variable [DecidableEq (Rot E)] {W : Finset (Rot E)}

theorem boost_mem (a : X ∈ (symmetric W)^k) (b : Z ∈ (symmetric W)^k) :
    boost Z X ∈ (symmetric W)^(8*k) := by
  have inv : Z⁻¹ ∈ (symmetric W)^k :=
    sym_sub (D:={Z}) (singleton_subset_iff.mpr b)
      (mem_insert_of_mem (mem_union_right _
        (Finset.mem_inv.mpr ⟨Z,mem_singleton_self _,rfl⟩)))
  have prod : Z⁻¹*X ∈ (symmetric W)^(k+k) := by
    rw [pow_add]
    exact mul_mem_mul inv a
  rw [show 8*k = ((k+k)*2)*2 by omega,pow_mul,pow_mul]
  exact pow_mem_pow (pow_mem_pow prod)

end Front
end BGT.Gap.Power.Rotations
