/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhResidualRank

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The field terms commute with all relatives. The chosen test precision is smaller than the scalar tolerance. -/

section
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

theorem FieldData.controls (z : FieldData t p s B J K η) (sub : Shrink s v (2^(t^97592800)))
    (n : ‖vec W‖ ≤ 1) (small : σ ≤ η*tower t 26278770)
    (move : Fixed (relatives v B) id W σ) :
    Fits W J K (t^70405000) (tower t 26268770)⁻¹ := by
  obtain ⟨b,hb⟩ := sub.2.1
  refine z.scalar _ sub b hb W ⟨(norm_lt_vec W).trans n,?_⟩
  exact fun _ h => (move _ (rel_pair hb h)).trans small

theorem Selected.precision (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    testScale t * rankTime t k η i ≤ η*tower t 26278770 := by
  obtain ⟨a,g,h,l⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have r := (rank_width z.big).1
  have w := le_mul_of_one_le_left (a.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have e : testScale t ≤ rankStep t := tower_mono (by have := z.big; omega) (by decide)
  exact (mul_le_mul_of_nonneg_right e a).trans (by linarith only [a,g,h,l,w])

end

/-! The selected complement has uniformly improved scalar approximation for all permitted tests. -/

section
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

theorem Selected.scalar (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i)) :
    ∃ a b c d : ℝ, RankError (Pᗮ.starProjection *
      (W - (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K))))
      (t^44355000) ((testScale t)^3)⁻¹ := by
  have keep := d.keep z.room.1 cap sub
  obtain ⟨a,e,f,g,h⟩ := z.controls keep n (d.precision z stop) move
  refine ⟨a,e,f,g,d.rank_error z cap stop sub n move (z.units.scaled a e f g) ?_ h⟩
  intro U hx
  have q := rel_sub keep.1 hx
  exact scalar_term (central_rel z.left q) (central_rel z.right q) _ _ _ _

end

/-! The full scalar component retains at least half its squared norm on the large complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem left_hs (P : Submodule ℝ E) (M : E →L[ℝ] E) :
    ‖vec (P.starProjection*M)‖ ≤ ‖vec M‖ := by
  have h := first_norm (vec M) P.starProjection
  rw [firstOp,mat_vec] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)

theorem remaining_angle (s : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E) :
    ‖vec M‖^2 ≤ 2*⟪vec (Pᗮ.starProjection*M),vec M⟫ := by
  have h := s.angle (Z:=P.starProjection*M) (fun x => proj_mem P (M x)) small
  have k := mul_le_mul_of_nonneg_right (left_hs P M) (norm_nonneg (vec M))
  have a : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rw [a,sub_mul,one_mul,vec_sub,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [h,k,le_abs_self ⟪vec (P.starProjection*M),vec M⟫]

theorem relative_rows (m : Scaled M) (image : ∀ x, Z x ∈ C)
    (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ)) (pos : 0 ≤ α) :
    |⟪vec Z,vec M⟫| ≤ ‖vec Z‖*(α*‖vec M‖) := by
  refine (rows_test image M).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right dim (norm_nonneg _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left m.hs pos))

end

/-! Removal of the scalar part on a compressed harmonic matrix. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem scalar_small (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1)
    (image : ∀ x, Z x ∈ C) (dim : √(finrank ℝ C:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : ‖vec (W-Pᗮ.starProjection*M-Z)‖ ≤ α) (tiny : α ≤ 1/8) :
    ‖vec M‖ ≤ 8*α := by
  have p := (norm_nonneg _).trans fit
  have u := remaining_angle a small
  have v := relative_rows a image dim p
  have n := norm_inner_le_norm (𝕜:=ℝ) (vec (W-Pᗮ.starProjection*M-Z)) (vec M)
  rw [Real.norm_eq_abs] at n
  have lower := (neg_le_abs _).trans
    (n.trans (mul_le_mul_of_nonneg_right fit (norm_nonneg _)))
  rw [vec_sub,vec_sub,inner_sub_left,inner_sub_left,real_inner_comm (vec M) (vec W),kill] at lower
  have t : ‖vec M‖^2 ≤ 2*(α*‖vec M‖ + ‖vec Z‖*(α*‖vec M‖)) := by
    linarith only [lower,u,(neg_le_abs _).trans v]
  have bound : ‖vec Z‖ ≤ 2+‖vec M‖ := by
    rw [vec_sub,vec_sub,norm_sub_rev] at fit
    have h := norm_sub_norm_le (vec Z) (vec W-vec (Pᗮ.starProjection*M))
    linarith only [h,fit,w,tiny,norm_sub_le (vec W) (vec (Pᗮ.starProjection*M)),left_hs Pᗮ M]
  by_cases z : ‖vec M‖ = 0
  · rw [z]; positivity
  have tv : ‖vec M‖ ≤ 2*(α+‖vec Z‖*α) := by
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
    linarith only [t]
  linarith only [tv,mul_le_mul_of_nonneg_right bound p,
    mul_le_mul_of_nonneg_left tiny (norm_nonneg (vec M))]

end

/-! An explicit Hilbert–Schmidt approximation for harmonic matrices supported on the selected complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

def ApproxRank (W : E →L[ℝ] E) (r : ℕ) (δ : ℝ) :=
  ∃ (C : Submodule ℝ E) (Z : E →L[ℝ] E), finrank ℝ C ≤ r ∧
    (∀ x, Z x ∈ C) ∧ ‖vec (W-Z)‖ ≤ δ

theorem harmonic_rank (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1) (support : Pᗮ.starProjection * W = W)
    (h : RankError (Pᗮ.starProjection * (W-M)) r δ)
    (dim : √(r:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : √(finrank ℝ E:ℝ)*δ ≤ α) (tiny : α ≤ 1/8) :
    ApproxRank W r (9*α) := by
  rw [mul_sub,support] at h
  obtain ⟨Q,Z,k,f,u⟩ := h
  have lower := (Real.sqrt_le_sqrt (Nat.cast_le.mpr k)).trans dim
  have n := (vec_small u).trans fit
  have m := scalar_small a small kill w f lower n tiny
  refine ⟨Q,Z,k,f,?_⟩
  rw [vec_sub,vec_sub,sub_right_comm] at n
  rw [vec_sub]
  linarith only [n,m,left_hs Pᗮ M,norm_sub_norm_le (vec W-vec Z) (vec (Pᗮ.starProjection*M))]

end

/-! The square-root loss from the extra rank is at most one over t^11700000. -/

section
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

theorem FieldData.mass_scale (z : FieldData t p s B J K η) :
    √(power t 44355000) ≤ (power t 11700000)⁻¹*√(finrank ℝ E:ℝ) ∧
    √(finrank ℝ E:ℝ)*((testScale t)^3)⁻¹ ≤ (power t 11700000)⁻¹ ∧
    (power t 11700000)⁻¹ ≤ 1/8 := by
  have t₀ := z.big
  have high : 6000001 ≤ t := by omega
  have a : 8 ≤ power t 11700000 := by
    unfold power
    exact_mod_cast (by omega : 8 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have b : 0 < power t 11700000 := by linarith
  have h : power t 70479000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  have d := (power_mono high (by decide : 11700000 ≤ (70479000:ℕ))).trans h
  obtain ⟨m,dim,_⟩ := z.test_room
  have s : 1 ≤ testScale t := by linarith
  refine ⟨?_,?_,by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a⟩
  · rw [le_inv_mul_iff₀ b]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (power_pos high _).le,sq,power_mul,power_mul]
    exact (power_mono high (by decide : 67755000 ≤ (70479000:ℕ))).trans h
  · have k := Real.sqrt_le_iff.mpr
      ⟨le_trans zero_le_one s,dim.trans (le_self_pow₀ s (by decide))⟩
    refine (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ ((testScale t)^3)⁻¹)).trans ?_
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) b,one_mul]
    exact (mul_le_mul_of_nonneg_left (d.trans dim) (by positivity)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ s (by decide)))

end

/-! A harmonic matrix supported on the large complement is uniformly near a low-rank matrix. -/

section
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

theorem Selected.harmonic (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (harm : PairHarmonic J K (vec W)) (supp : Pᗮ.starProjection*W = W) :
    ApproxRank W (t^44355000) (9*(power t 11700000)⁻¹) := by
  obtain ⟨a,e,f,g,h⟩ := d.scalar z cap stop sub n move
  obtain ⟨dim,fit,tiny⟩ := z.mass_scale
  have l := z.room.2.2.1
  have r := d.rank
  exact harmonic_rank (z.units.scaled a e f g) (by omega) (harm a e f g)
    n supp h dim fit tiny

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
