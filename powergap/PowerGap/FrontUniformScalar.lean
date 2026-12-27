/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualRank

/-! The field terms commute with all relatives. The chosen test precision is smaller than the scalar tolerance. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem scalar_term (j : J*W = W*J) (k : K*W = W*K) (a b c d : ℝ) :
    (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))*W =
      W*(((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)) := by
  have h : J*K*W = W*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h,j,k]

theorem FieldData.controls (z : FieldData t p s B J K η) (sub : Shrink s v (2^(t^81122800)))
    (n : ‖vec W‖ ≤ 1) (small : σ ≤ η*tower t 22840000)
    (move : Fixed (relatives v B) id W σ) :
    Fits W J K (t^53935000) (tower t 22830000)⁻¹ := by
  obtain ⟨b,hb⟩ := sub.2.1
  refine z.scalar _ sub b hb W ⟨(norm_lt_vec W).trans n,?_⟩
  exact fun _ h => (move _ (rel_pair hb h)).trans small

theorem Selected.precision (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    testScale t * rankTime t k η i ≤ η*tower t 22840000 := by
  obtain ⟨a,g,h,l⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have r := (rank_width z.big).1
  have w := le_mul_of_one_le_left (a.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have e : testScale t ≤ rankStep t := tower_mono (by have := z.big; omega) (by decide)
  exact (mul_le_mul_of_nonneg_right e a).trans (by linarith only [a,g,h,l,w])


end Front
end BGT.Gap.Power.Rotations
