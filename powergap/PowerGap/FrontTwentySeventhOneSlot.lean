/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhFourthMass

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Bound the compressed mass of any family in the supported harmonic space by two one-slot estimates. -/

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

variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}
    {Ω : Type} {T₀ : Finset Ω} {y : Ω → (E ⊗[ℝ] E)} {μ : ℝ}

theorem Selected.pair_mass (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^44354700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (harm : ∀ x ∈ L₀, PairHarmonic J K x)
    (supp : ∀ x ∈ L₀, Pᗮ.starProjection * mat x = mat x)
    (mem : ∀ j ∈ T₀, y j ∈ L₀) (size : ∑ j ∈ T₀, ‖y j‖^2 ≤ μ) (mp : 0 < μ)
    (Q : Submodule ℝ E)
    (left : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, lg (squash Q (y j))‖ ≤ 3*μ)
    (right : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, rg (squash Q (y j))‖ ≤ 3*μ) :
    ∑ j ∈ T₀, ‖vec (squash Q (y j))‖^2 ≤ 171*((power t 11700000)⁻¹)^2*μ := by
  have p : (0:ℝ) < finrank ℝ E := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine fourth_mass (r:=t^44355000) ?_ mem size p z.mass_scale.1 mp left right
  intro x hx nx
  exact (d.matrix_space z stop small near sp fee x hx nx (harm x hx) (supp x hx)).shrink
    Q.starProjection_norm_le Q.starProjection_norm_le

end

/-! A spectral cut bounds the quadratic form in terms of the leakage into its high space. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem diag_entry (diag : Diagonal f W w₀) (i : ι) :
    ⟪W (f i),f i⟫ = w₀ i := by
  rw [diag.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
    one_pow,mul_one]

omit [FiniteDimensional ℝ E] in
theorem diag_data {f₀ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} (c : Covariance W) (diag : Diagonal f₀ W a) :
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i ≤ 1) ∧ ∀ i, a i ≤ 1 := by
  have nn (i) := (c.positive _).trans_eq (diag_entry diag i)
  have tr := c.trace f₀
  simp only [diag_entry diag] at tr
  exact ⟨nn,tr,fun i => (single_le_sum (f:=a) (fun j _ => nn j) (mem_univ i)).trans tr⟩

theorem cut_bound (diag : Diagonal f W w₀) (lo : ∀ i ∉ u, w₀ i ≤ θ)
    (tp : 0 ≤ θ) (bound : ∀ i, w₀ i ≤ 1) (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ‖(axis f u).starProjection x‖^2 := by
  classical
  rw [eval_quad diag,norm_quad f,← one_mul (‖(axis f u).starProjection x‖^2),
    norm_quad f,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ u
  · have e := inner_starProjection_left_eq_right (axis f u) (f i) x
    rw [axis_proj,ite_eq_left hi,one_smul] at e
    rw [← e,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (bound i) (sq_nonneg ⟪f i,x⟫),
      mul_nonneg tp (sq_nonneg ⟪f i,x⟫)]
  exact (mul_le_mul_of_nonneg_right (lo i hi) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

end

/-! Control every vector outside a common exceptional space by an approximately preserved marginal. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

theorem peak_control (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ)
    (capture : ∀ H : Submodule ℝ E, finrank ℝ H ≤ n → Fixed s A₀ H.starProjection τ →
      ∀ y ∈ Cᗮ, ‖H.starProjection y‖ ≤ δ*‖y‖) (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ (θ+(finrank ℝ E:ℝ)*g+δ^2)*‖x‖^2 := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,bd⟩ := diag_data c d
  obtain ⟨u,sz,sep,lo⟩ := cut_top gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  have stable : Fixed s A₀ (axis f u).starProjection τ := by
    intro i hi
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi)
    rw [Fintype.card_fin] at h
    exact h.trans fit
  have e := capture (axis f u) ((axis_rank _ _).le.trans sz) stable _ hx
  refine (cut_bound d lo (by positivity) bd x).trans ?_
  rw [add_mul (_+_) (δ^2),← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) e _)

end

/-! Parameters for the marginal cut and the compression error. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {d a m : ℝ}

theorem peak_half (big : 5 ≤ n) :
    1 ≤ (↑(n/2:ℕ):ℝ)*(5/(2*(n:ℝ))) := by
  have e : 0 < n := by omega
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : 2*n ≤ (n/2)*5)

theorem peak_budget (big : 80000 ≤ a) (pos : 0 < d) (dim : d ≤ a)
    (price : a^12 ≤ m) (ep : 0 ≤ η) :
    d^2*(((a^4)⁻¹)⁻¹*(a^4*η)) ≤ m*η ∧
    5/(2*d)+d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 3/d := by
  have ap : 0 < a := by linarith
  have one : 1 ≤ a := by linarith
  have am := (le_self_pow₀ one (by decide : (12:ℕ) ≠ 0)).trans price
  have mp := ap.trans_le am
  have inv : m⁻¹ ≤ a⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le ap am
  constructor
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^4*(a^4*η)) := by gcongr
      _ = a^10*η := by ring
      _ ≤ m*η := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ one (by decide : 10 ≤ (12:ℕ))).trans price) ep
  have b : d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 1/(2*d) := by
    calc
      _ ≤ a*(a^4)⁻¹+(3*(a⁻¹+a⁻¹))^2 := by gcongr
      _ ≤ 1/(2*a) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right big ap.le,big]
      _ ≤ 1/(2*d) := by gcongr
  rw [add_assoc]
  refine (add_le_add le_rfl b).trans_eq ?_
  field_simp
  ring

end

/-! A single enlarged projection handles all one-slot tests on the unchanged label set. -/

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

abbrev RetainedX (t k i : ℕ) (u : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (P C : Submodule ℝ E) :=
  Extension J K (relatives u B) P C (t^70405000) (t^26050000)
    (rankStep t*rankTime t k η i) (rankTime t k η (i+1)) (localError t)

theorem Selected.same (d : Selected t k b s B J K η i u P) :
    Shrink u u (2^b) :=
  ⟨Subset.rfl,d.sub.2.1,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem Selected.enlarge (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^44355000 :=
  d.additional z cap stop d.same

theorem Selected.captured (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (T : Submodule ℝ E)
    (size : finrank ℝ T ≤ finrank ℝ E / 2)
    (fix : Fixed (relatives u B) id T.starProjection (rankStep t*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ‖T.starProjection x‖ ≤ localError t*‖x‖ := by
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have p := (rank_width z.big).1
  have m := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 26278770 := by
    linarith only [m,l,g,h,r]
  have rank := small_fixed (z.rigid _ (d.keep z.room.1 cap d.same)) fee
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) fix
  exact ext.cap.unit rank fix hx

end

/-! Every sufficiently stable covariance is flat on the complement of the chosen extension. -/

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

theorem Selected.one_slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (c : Covariance W)
    (fix : Fixed (relatives u B) id W ((testScale t)^4*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 70405000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have lo := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨budget,pay⟩ := peak_budget a pos dim step lo
  have w := peak_control (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹) c fix (by positivity) (by positivity) (peak_half big) budget
    (d.captured z cap stop ext) x hx
  exact w.trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
