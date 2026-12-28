/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhResidualPath

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A maximum packing in a thin image has small logarithmic cardinality. -/

section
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

end

/-! Reduce large operator norm to a single positive directional test. -/

section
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

variable {C₁ C₂ : Finset E}

omit [FiniteDimensional ℝ E] in
theorem mesh_contract (p : ‖M‖ ≤ 1) (v : ‖x‖ ≤ 1) : ‖M x‖ ≤ 1 :=
  (M.le_opNorm x).trans ((mul_le_mul p v (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

omit [FiniteDimensional ℝ E] in
theorem unit_witness (p : 0 ≤ a) (h : a < ‖M‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ a < ‖M x‖ := by
  by_contra! u
  apply h.not_ge
  apply opNorm_le_bound _ p
  intro y
  by_cases v : y = 0
  · simp [v]
  have b := norm_pos_iff.mpr v
  have m := u (‖y‖⁻¹ • y) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ b.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b,mul_comm] at m
  exact m

theorem mesh_witness (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁)
    (v : ImageMesh M C₂) (h : 1/1000 < ‖M*op X*M‖) :
    ∃ i ∈ C₁, ∃ j ∈ C₂, 1/2000 < ⟪adjoint M i,X (M j)⟫ := by
  obtain ⟨y,q,d⟩ := unit_witness (by norm_num) h
  by_contra! m
  refine d.not_ge (norm_from_tests _ ?_)
  intro x r
  obtain ⟨i,hi,a⟩ := u.near x r
  obtain ⟨j,hj,b⟩ := v.near y q
  have s := ((real_inner_le_norm (adjoint M x-adjoint M i) (X (M y))).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((X.norm_map _).le.trans (mesh_contract p q)))).trans a
  have t := ((real_inner_le_norm (adjoint M i) (X (M y-M j))).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (mesh_contract ((adjoint.norm_map _).le.trans p) (u.unit i hi)))).trans ((X.norm_map _).le.trans b)
  rw [inner_sub_left] at s
  rw [map_sub,inner_sub_right] at t
  change ⟪M (X (M y)),x⟫ ≤ _
  rw [real_inner_comm,← adjoint_inner_left]
  linarith only [s,t,m i hi j hj]

end

/-! Explicit exponential rate for a single pair of unit balls. -/

section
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

variable {C₁ C₂ : Finset E}

omit [FiniteDimensional ℝ E] in
theorem mesh_rate (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (c : ‖P₀ x‖ ≤ 1/100000)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) (e : (n:ℝ)*ρ ≤ 1/100000) :
    (n:ℝ)*(dR E/10000*ρ)+dR E/10000*⟪P₀ x,y⟫+
      (dR E/10000)^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖P₀ x‖^2) ≤ 22*dR E/10^9 := by
  have b : 0 < dR Qᗮ := by linarith only [d,p]
  have h : (dR E/10000)^2/dR Qᗮ ≤ 20*dR E/10^9 := by
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  have q := ((real_inner_le_norm (P₀ x) y).trans
    (mul_le_of_le_one_right (norm_nonneg _) v)).trans c
  have w := mul_le_of_le_one_right (by positivity : 0 ≤ (dR E/10000)^2/dR Qᗮ)
    (show ‖x‖^2-‖P₀ x‖^2 ≤ 1 by
      nlinarith only [u,norm_nonneg x,sq_nonneg ‖P₀ x‖])
  change _ + (dR E/10000)^2/dR Qᗮ*_ ≤ _
  linarith only [w,h,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left q p.le]

theorem thin_moment (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K (dR E/10000) ρ T)
    (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (e : (n:ℝ)*ρ ≤ 1/100000)
    (a : ∀ i ∈ s, ‖f i‖ ≤ 1) (b : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (c : ∀ i ∈ s, ‖P₀ (f i)‖ ≤ 1/100000) (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (dR E/10000*⟪f i,U (g i)⟫)) ≤
      (∑ i ∈ s, w₀ i)*exp (22*dR E/10^9) := by
  obtain ⟨U,r,v⟩ := u.average h a b w
  refine ⟨U,r,v.trans ?_⟩
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mesh_rate p d (c i hi) (a i hi) (b i hi) e)) (w i hi)

end

/-! A union estimate over the two image meshes without absolute-value signs. -/

section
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

variable {C₁ C₂ : Finset E}

def mesh_test (M : E →L[ℝ] E) (B : I → Rot E) (U : Rot E) (w₀ : I → ℝ)
    (j : I × (E × E)) : ℝ :=
  w₀ j.1 * exp (dR E/10000*⟪adjoint M j.2.1,U (B j.1 (M j.2.2))⟫)

theorem mesh_lower (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (B : I → Rot E) (X : Rot E) :
    (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) * exp (50*dR E/10^9) ≤
      ∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), mesh_test M B X w₀ j := by
  have nn (i : I) (h : i ∈ s) (j : E × E) : 0 ≤ mesh_test M B X w₀ (i,j) :=
    mul_nonneg (w _ h) (exp_pos _).le
  rw [Finset.sum_product,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => 1/1000 < ‖M * op (X*B i) * M‖) s)
    fun i hi _ => sum_nonneg fun j _ => nn i hi j)
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h⟩ := mem_filter.mp hi
  obtain ⟨x,hx,y,hy,d⟩ := mesh_witness p u v h
  refine le_trans ?_ (single_le_sum (f:=fun j => mesh_test M B X w₀ (i,j))
    (fun j _ => nn i a j) (show (x,y) ∈ C₁ ×ˢ C₂ from mem_product.mpr ⟨hx,hy⟩))
  apply mul_le_mul_of_nonneg_left _ (w _ a)
  apply exp_le_exp.mpr
  change _ ≤ dR E/10000 * ⟪adjoint M x,(X*B i) (M y)⟫
  have e : 0 ≤ dR E := by unfold dR; positivity
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left d.le
    (by positivity : 0 ≤ dR E/10000))

theorem mesh_sum (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∑ i ∈ s, w₀ i = 1) :
    (∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), w₀ j.1) * exp (22*dR E/10^9) ≤ exp (24*dR E/10^9) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum,w,mul_one,card_product,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul u.size v.size (by positivity)
    (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

end

/-! Exponential tail for one product of allowed local rotations against any probability list. -/

section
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

variable {C₁ C₂ : Finset E}

theorem ProjectionPath.tail (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (B : I → Rot E) (w : ∀ i ∈ s, 0 ≤ w₀ i) (tot : ∑ i ∈ s, w₀ i = 1) :
    ∃ X, RotationPath D Q J K n X ∧
      (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) ≤ exp (-(dR E/10^8)) := by
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  let ρ := (1/100000:ℝ)/((n:ℝ)+1)
  have e : (n:ℝ)*ρ ≤ 1/100000 := by
    unfold ρ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T,k⟩ := sphere_average sc f dim (by positivity : 0 ≤ dR E/10000)
    (by unfold ρ; positivity : 0 < ρ)
  have q := (adjoint.norm_map _).le.trans p
  obtain ⟨C₁,u⟩ := small_mesh q (by rw [vec_adjoint];exact h)
  obtain ⟨C₂,v⟩ := small_mesh p h
  let L := s ×ˢ (C₁ ×ˢ C₂)
  have a (j : I × E × E) (m : j ∈ L) : ‖j.2.1‖ ≤ 1 :=
    u.unit _ (mem_product.mp (mem_product.mp m).2).1
  have b (j : I × E × E) (m : j ∈ L) : ‖B j.1 (M j.2.2)‖ ≤ 1 :=
    ((B _).norm_map _).le.trans
      (mesh_contract p (v.unit _ (mem_product.mp (mem_product.mp m).2).2))
  have z (j : I × E × E) (m : j ∈ L) : ‖P₀ (adjoint M j.2.1)‖ ≤ 1/100000 :=
    ((P₀*adjoint M).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (a j m)).trans c)
  obtain ⟨X,r,l⟩ := thin_moment path k d half e (s:=L) (f:=fun j => adjoint M j.2.1)
    (g:=fun j => B j.1 (M j.2.2)) (w₀:=fun j => w₀ j.1)
    (fun j m => mesh_contract q (a j m)) b z (fun _ m => w _ (mem_product.mp m).1)
  refine ⟨X,r,le_of_mul_le_mul_right ?_ (exp_pos (50*dR E/10^9))⟩
  refine (mesh_lower p u v w B X).trans (l.trans ((mesh_sum u v tot).trans ?_))
  rw [← exp_add,exp_le_exp]
  linarith only [d]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
