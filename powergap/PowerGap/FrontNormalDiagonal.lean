/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalInput

/-! On the good space the displacement in every unit direction is controlled by its mean square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


open Sketch.CutGram

omit [FiniteDimensional ℝ E] in
theorem scalar_one (J K : E →L[ℝ] E) : LineScalar J K 1 :=
  ⟨1,0,0,0,by simp⟩

omit [FiniteDimensional ℝ E] in
theorem offset_energy (X : Rot E) (v : E) :
    ‖offset X v‖^2 = 2*‖v‖^2-2*⟪op X v,v⟫ := by
  change ‖X v-v‖^2 = 2*‖v‖^2-2*⟪X v,v⟫
  rw [norm_sub_sq_real,X.norm_map]
  ring

theorem uniform_move (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    dR E*‖offset X x‖^2 ≤ 2*‖vec (offset X)‖^2+16*dR E*a := by
  obtain ⟨e,g,w⟩ := align Q
  have u : dR E ≤ 2*g.card := by
    have k := w.count
    have l := card_add_card_compl g
    rw [Fintype.card_fin] at l
    unfold dR
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*g.card)
  have j : ‖(1:E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun z => by simp
  have r : (g.card:ℝ)*(‖offset X x‖^2-16*a) ≤ ‖vec (offset X)‖^2 := by
    rw [vec_norm e,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ g) fun i _ _ => sq_nonneg _)
    apply sum_le_sum
    intro i hi
    have m := e.orthonormal.norm_eq_one i
    have b := (abs_le.mp (line_compare s f dim p c (scalar_one J K) j h (w.left i hi) n m)).1
    rw [offset_energy,offset_energy,n,m]
    change -(8*a) ≤ ⟪op X x,x⟫-⟪op X (e i),e i⟫ at b
    linarith only [b]
  rcases le_total (‖offset X x‖^2-16*a) 0 with v|v
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (dR_nonneg E) v,sq_nonneg ‖vec (offset X)‖]
  linarith only [r,mul_le_mul_of_nonneg_right u v]

end Front
end BGT.Gap.Power.Rotations
