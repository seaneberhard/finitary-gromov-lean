/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualPath

/-! A maximum packing in a thin image has small logarithmic cardinality. -/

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


structure ImageMesh (M : E →L[ℝ] E) (F : Finset E) : Prop where
  unit : ∀ x ∈ F, ‖x‖ ≤ 1
  near : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖M x-M y‖ ≤ 1/10000
  size : (F.card:ℝ) ≤ exp (dR E / 10^9)

theorem mesh_distance (p : ‖M‖ ≤ 1) (q : ‖M*Pᗮ.starProjection‖ ≤ a) (r : 0 ≤ a)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ‖M x-M y‖ ≤ ‖P.orthogonalProjectionOnto x-P.orthogonalProjectionOnto y‖ + (a+a) := by
  have h (z : E) (w : ‖z‖ ≤ 1) : ‖M (Pᗮ.starProjection z)‖ ≤ a :=
    ((M*Pᗮ.starProjection).le_opNorm z).trans
      ((mul_le_mul q w (norm_nonneg _) r).trans_eq (mul_one _))
  have k := (M.le_opNorm (P.starProjection x - P.starProjection y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) p)
  rw [map_sub] at k
  have e (z : E) : M (P.starProjection z) + M (Pᗮ.starProjection z) = M z := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [← e x,← e y,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add k ((norm_sub_le _ _).trans (add_le_add (h x u) (h y v))))

theorem small_mesh (p : ‖M‖ ≤ 1) (q : ‖vec M‖^2 ≤ dR E / 10^20) :
    ∃ F, ImageMesh M F := by
  classical
  obtain ⟨F,_,m⟩ := maximum_net (fun x : E => ‖x‖ ≤ 1) (fun x => M x)
    ⟨0,by simp⟩ (fun x hx => (M.le_opNorm x).trans ((mul_le_mul p hx (norm_nonneg _)
      zero_le_one).trans_eq (mul_one _))) (by norm_num : (0:ℝ) < 1/10000)
  refine ⟨F,m.good,m.cover (by norm_num),?_⟩
  obtain ⟨P,d,b⟩ := singular_cut M (by norm_num : (0:ℝ) ≤ 1/40000)
  rw [← vec_square] at d
  have apart (x : E) (u : x ∈ F) (y : E) (v : y ∈ F) (ne : x ≠ y) :
      1/40000+1/40000 ≤ ‖P.orthogonalProjectionOnto x-P.orthogonalProjectionOnto y‖ := by
    have a : 1/10000 < ‖M x-M y‖ := m.apart x u y v ne
    linarith only [a,mesh_distance p b (by norm_num) (m.good x u) (m.good y v)]
  have h := ball_count F (fun x => P.orthogonalProjectionOnto x) (a:=1/40000) (R:=1)
    (l:=16) (by norm_num) (by norm_num)
    (fun x hx => (P.norm_starProjection_apply_le x).trans (m.good x hx)) apart
  calc
    _ ≤ (2:ℝ)^(16*finrank ℝ P) := by exact_mod_cast h
    _ ≤ (exp 1)^(16*finrank ℝ P) := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      unfold dR at *
      linarith only [d,q]

end Front
end BGT.Gap.Power.Rotations
