/- Uniform selected blocks. Growth project. Apache-2.0. -/
module
public import PowerGap.UniformSelected


@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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

theorem Selected.pair_mass (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^(indexDim-220000*Θ.v+3992*Θ.u))
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (harm : ∀ x ∈ L₀, PairHarmonic J K x)
    (supp : ∀ x ∈ L₀, Pᗮ.starProjection * mat x = mat x)
    (mem : ∀ j ∈ T₀, y j ∈ L₀) (size : ∑ j ∈ T₀, ‖y j‖^2 ≤ μ) (mp : 0 < μ)
    (Q : Submodule ℝ E)
    (left : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, lg (squash Q (y j))‖ ≤ 3*μ)
    (right : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, rg (squash Q (y j))‖ ≤ 3*μ) :
    ∑ j ∈ T₀, ‖vec (squash Q (y j))‖^2 ≤ 171*((power t (110000*Θ.v-22000*Θ.u))⁻¹)^2*μ := by
  have p : (0:ℝ) < finrank ℝ E := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine fourth_mass (r:=t^(indexDim-220000*Θ.v+4000*Θ.u)) ?_ mem size p z.mass_scale.1 mp left right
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
  Extension J K (relatives u B) P C (t^(indexDim-360*Θ.u)) (t^(220000*Θ.v-4360*Θ.u))
    (rankStep t*rankTime t k η i) (rankTime t k η (i+1)) (localError t)

theorem Selected.same (d : Selected t k b s B J K η i u P) :
    Shrink u u (2^b) :=
  ⟨Subset.rfl,d.sub.2.1,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem Selected.enlarge (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^(indexDim-220000*Θ.v+4000*Θ.u) :=
  d.additional z cap stop d.same

theorem Selected.captured (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (T : Submodule ℝ E)
    (size : finrank ℝ T ≤ finrank ℝ E / 2)
    (fix : Fixed (relatives u B) id T.starProjection (rankStep t*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ‖T.starProjection x‖ ≤ localError t*‖x‖ := by
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have p := (rank_width z.big).1
  have m := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t (220000*Θ.v-1340*Θ.u) := by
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (c : Covariance W)
    (fix : Fixed (relatives u B) id W ((testScale t)^4*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 (indexDim-360*Θ.u))).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have lo := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨budget,pay⟩ := peak_budget a pos dim step lo
  have w := peak_control (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹) c fix (by positivity) (by positivity) (peak_half big) budget
    (d.captured z cap stop ext) x hx
  exact w.trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A family of rectangular matrices gives a one-slot covariance by summing its right Gram matrices. -/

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

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

def slotCov (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) : E →L[ℝ] E :=
  ∑ i ∈ u, (adjoint (w i)).comp (w i)

theorem slot_inner (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ i ∈ u, ⟪w i x,w i y⟫ := by
  rw [slotCov,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => adjoint_inner_left _ _ _

theorem slot_sq (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x : E) :
    ⟪slotCov u w x,x⟫ = ∑ i ∈ u, ‖w i x‖^2 := by
  rw [slot_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem slot_symm (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) :
    (slotCov u w).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪slotCov u w x,y⟫ = ⟪x,slotCov u w y⟫
  rw [real_inner_comm (slotCov u w y) x,slot_inner,slot_inner]
  exact sum_congr rfl fun _ _ => real_inner_comm _ _

theorem slot_cov (h : ∑ i ∈ u, ‖vec (w i)‖^2 ≤ 1) : Covariance (slotCov u w) := by
  refine ⟨slot_symm u w,?_,?_⟩
  · intro x
    rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  intro b
  simp only [slot_sq]
  rw [sum_comm]
  simp only [vec_norm b] at h
  exact h

end

/-! One-slot partial traces for arbitrary finite decompositions, in any basis of the remaining slots. -/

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

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {S : G →L[ℝ] G} {h : Ω → G} {j : E → F → G}

def Decomposes (S : G →L[ℝ] G) (u : Finset Ω) (h : Ω → G) :=
  ∀ x y, ⟪S x,y⟫ = ∑ i ∈ u, ⟪h i,x⟫*⟪h i,y⟫

def Factors (j : E → F → G) (h : Ω → G) (w : Ω → (E →L[ℝ] F)) :=
  ∀ i x y, ⟪h i,j x y⟫ = ⟪w i x,y⟫

theorem Decomposes.partial_trace {ι : Type} [Fintype ι] (d : Decomposes S u h)
    (link : Factors j h w) (b : OrthonormalBasis ι ℝ F) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ r, ⟪S (j x (b r)),j y (b r)⟫ := by
  simp only [slot_inner,d _ _,link _ _ _]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← b.sum_inner_mul_inner (w i x) (w i y)]
  exact sum_congr rfl fun _ _ => by rw [real_inner_comm (w i y)]

end

/-! Operator commutation is equivalent to stability of all bilinear coefficients. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open ContinuousLinearMap
variable {W : E →L[ℝ] E}

theorem move_formula (W : E →L[ℝ] E) (X : Rot E) (x y : E) :
    ⟪W (X x),X y⟫-⟪W x,y⟫ = ⟪(W*op X-op X*W) x,X y⟫ := by
  change _ = ⟪W (X x)-X (W x),X y⟫
  rw [inner_sub_left,X.inner_map_map]

theorem move_test (fix : commError W X ≤ η) (x y : E) :
    |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖ := by
  rw [move_formula,← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact mul_le_mul_of_nonneg_right (((W*op X-op X*W).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right fix (norm_nonneg x))) (norm_nonneg _)

theorem move_of_test (p : 0 ≤ η)
    (fix : ∀ x y, |⟪W (X x),X y⟫-⟪W x,y⟫| ≤ η*‖x‖*‖y‖) : commError W X ≤ η := by
  apply opNorm_le_bound _ p
  intro x
  by_cases h : (W*op X-op X*W) x = 0
  · rw [h,norm_zero]
    positivity
  have u := fix x (X.symm ((W*op X-op X*W) x))
  rw [move_formula,X.apply_symm_apply,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),X.symm.norm_map,sq] at u
  exact le_of_mul_le_mul_right u (norm_pos_iff.mpr h)

end

/-! Taking a partial trace costs at most the dimension of the remaining slots in operator norm. -/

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

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {S : G →L[ℝ] G} {h : Ω → G} {j : E → F → G}

theorem Decomposes.slot_fixed (d : Decomposes S u h) (link : Factors j h w)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖) (U : Rot E) (V : Rot F) (L : Rot G)
    (action : ∀ x y, j (U x) (V y) = L (j x y)) (fix : commError S L ≤ ε) :
    commError (slotCov u w) U ≤ (finrank ℝ F:ℝ)*ε := by
  let b := stdOrthonormalBasis ℝ F
  have ep := (commError_nonneg _ _).trans fix
  apply move_of_test (by positivity)
  intro x y
  rw [d.partial_trace link (b.map V),d.partial_trace link b x y,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ F), ε*‖x‖*‖y‖ := by
      apply sum_le_sum
      intro i _
      rw [OrthonormalBasis.map_apply,action,action]
      refine (move_test fix _ _).trans_eq ?_
      rw [length,length,b.orthonormal.norm_eq_one,mul_one,mul_one]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end

/-! Domination for the compressed Gram sum over any subfamily. -/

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

variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}

theorem slot_norm (p : 0 ≤ a) (bound : ∀ x, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2) :
    ‖slotCov u w‖ ≤ a := by
  obtain ⟨b,l,d⟩ := exists_diagonal (slot_symm u w)
  apply diagonal_bound b b _ l d.eval p
  intro i
  rw [← diag_entry d]
  refine ⟨?_,?_⟩
  · rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  simpa only [b.orthonormal.norm_eq_one,one_pow,mul_one] using bound (b i)

theorem slot_dominate {z : Ω → (E →L[ℝ] F)}
    (p : 0 ≤ a) (sub : v ⊆ u)
    (bound : ∀ x ∈ Q, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2)
    (le : ∀ i ∈ v, ∀ x, ‖z i x‖ ≤ ‖w i (Q.starProjection x)‖) :
    ‖slotCov v z‖ ≤ a := by
  apply slot_norm p
  intro x
  have f := bound _ (proj_mem Q x)
  rw [slot_sq] at f ⊢
  have l := sum_le_sum (s:=v) (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (le i hi x) 2)
  exact l.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    (f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
       (Q.norm_starProjection_apply_le _) 2) p)))

theorem slot_rg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v z = ∑ i ∈ v, rg (z i) := rfl

theorem slot_lg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v (fun i => adjoint (z i)) = ∑ i ∈ v, lg (z i) := by
  rw [slot_rg]
  simp only [rg,lg,adjoint_adjoint]

end

/-! A marginal estimate under one common projection chosen independently of the covariance and of its decomposition. -/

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

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

theorem Selected.slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {H : G →L[ℝ] G} {D₀ : Rot E → Rot G} {j : E → F → G} {h : Ω → G}
    {w g : Ω → (E →L[ℝ] F)}
    (decomp : Decomposes H o h) (link : Factors j h w) (size : ∑ l ∈ o, ‖vec (w l)‖^2 ≤ 1)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖)
    (action : ∀ U : Rot E, ∃ V : Rot F, ∀ x y, j (U x) (V y) = D₀ U (j x y))
    (fix : Fixed (relatives u B) D₀ H ε)
    (fee : (finrank ℝ F:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o)
    (le : ∀ l ∈ q₀, ∀ x, ‖g l x‖ ≤ ‖w l (Cᗮ.starProjection x)‖) :
    (finrank ℝ E:ℝ)*‖slotCov q₀ g‖ ≤ 3 := by
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have r : Fixed (relatives u B) id (slotCov o w) ((testScale t)^4*rankTime t k η i) := by
    intro U hu
    obtain ⟨V,act⟩ := action U
    exact (decomp.slot_fixed link length U V _ act (fix U hu)).trans fee
  exact (le_div_iff₀' pos).mp (slot_dominate (by positivity) sub
    (d.one_slot z cap stop ext (slot_cov size) r) le)

end

/-! Apply the common one-slot estimate in both orientations, even for subfamilies chosen after compression. -/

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

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

theorem Selected.pair_slots (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (decomp : Decomposes S o y) (size : ∑ l ∈ o, ‖y l‖^2 ≤ 1)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o) :
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, lg (squash Cᗮ (y l))‖ ≤ 3 ∧
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, rg (squash Cᗮ (y l))‖ ≤ 3 := by
  constructor
  · rw [← slot_lg q₀ (fun l => squash Cᗮ (y l))]
    have a : Factors (fun x y : E => x ⊗ₜ[ℝ] y) y (fun l => adjoint (mat (y l))) := by
      intro l x w
      rw [← vec_inner,vec_mat]
    refine d.slot z cap stop ext decomp a ?_ (fun _ _ => norm_tmul _ _)
      (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
    · simpa only [vec_adjoint,vec_mat] using size
    intro l _ x
    change ‖adjoint (Cᗮ.starProjection*mat (y l)*Cᗮ.starProjection) x‖ ≤ _
    rw [transpose_mul,transpose_mul,proj_adj]
    exact Cᗮ.norm_starProjection_apply_le _
  rw [← slot_rg q₀ (fun l => squash Cᗮ (y l))]
  have a : Factors (fun x y : E => y ⊗ₜ[ℝ] x) y (fun l => mat (y l)) :=
    fun l _ _ => (mat_inner (y l) _ _).symm
  refine d.slot z cap stop ext decomp a ?_ (fun x y => by rw [norm_tmul,mul_comm])
    (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
  · simpa only [vec_mat] using size
  intro l _ x
  exact Cᗮ.norm_starProjection_apply_le _

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Weighted spectral vectors give the covariance and every partial sum exactly. -/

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

def weighted (f : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (i : ι) := √(w i) • f i

def packet (u : Finset ι) (y : ι → E) : E →L[ℝ] E :=
  ∑ i ∈ u, rankOne ℝ (y i) (y i)

omit [FiniteDimensional ℝ E] in
theorem weighted_norm (f : OrthonormalBasis ι ℝ E) (nn : ∀ i, 0 ≤ w₀ i) (i : ι) :
    ‖weighted f w₀ i‖^2 = w₀ i := by
  rw [weighted,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (nn i)]

omit [FiniteDimensional ℝ E] in
theorem weighted_at [DecidableEq ι] (f : OrthonormalBasis ι ℝ E)
    (nn : ∀ i, 0 ≤ w₀ i) (u : Finset ι) (i : ι) :
    packet u (weighted f w₀) (f i) = if i ∈ u then w₀ i • f i else 0 := by
  rw [packet,_root_.sum_apply]
  have off (j : ι) (_ : j ∈ u) (ne : j ≠ i) :
      rankOne ℝ (weighted f w₀ j) (weighted f w₀ j) (f i) = 0 := by
    rw [weighted,rankOne_apply,real_inner_smul_left,f.orthonormal.inner_eq_zero ne,
      mul_zero,zero_smul]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sum_eq_single_of_mem i h off,weighted,rankOne_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
      one_pow,mul_one,smul_smul,← sq,Real.sq_sqrt (nn i)]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => off j hj (by rintro rfl; contradiction)

end

/-! Second moment of the lower spectral piece and mass of the compressed upper piece. -/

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
theorem decomp_diag (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i) :
    Decomposes W univ (weighted f w₀) := by
  classical
  have e : W = packet univ (weighted f w₀) := by
    apply basis_ext f
    intro i
    rw [diag.eval,weighted_at f nn,ite_eq_left (mem_univ _)]
  rw [e]
  intro x y
  rw [packet,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => by rw [rankOne_apply,real_inner_smul_left]

theorem packet_low (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i)
    (lo : ∀ i ∉ u, w₀ i ≤ θ) (tp : 0 ≤ θ) (tr : ∑ i, w₀ i ≤ 1) :
    ‖vec (W-packet u (weighted f w₀))‖^2 ≤ θ := by
  classical
  rw [vec_norm f]
  refine le_trans ?_ (mul_le_of_le_one_right tp tr)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_apply,diag.eval,weighted_at f nn]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sub_self,norm_zero]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg tp (nn i)
  rw [ite_eq_right h,sub_zero,norm_smul,f.orthonormal.norm_eq_one,mul_one,
    Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (lo i h) (nn i)

theorem vec_dyad (x : E) : ‖vec (rankOne ℝ x x)‖ = ‖x‖^2 := by
  rw [← mat_pure,vec_mat,norm_tmul,sq]

omit [Fintype ι] in
theorem packet_upper (u : Finset ι) (y : ι → E) :
    ‖vec (packet u y)‖ ≤ ∑ i ∈ u, ‖y i‖^2 := by
  rw [packet,vec_total]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => vec_dyad _)

end

/-! Contraction of spectral packets on both sides. -/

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

omit [Fintype ι] in
theorem packet_image (T : E →L[ℝ] E) (u : Finset ι) (y : ι → E) :
    T * packet u y * adjoint T = packet u (fun i => T (y i)) := by
  rw [packet,packet,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ext x
  change T (rankOne ℝ (y i) (y i) (adjoint T x)) =
    rankOne ℝ (T (y i)) (T (y i)) x
  rw [rankOne_apply,rankOne_apply,adjoint_inner_right,map_smul]

omit [Fintype ι] in
theorem compress_packet {y : ι → E} (con : ‖T‖ ≤ 1)
    (lo : ‖vec (W-packet u y)‖^2 ≤ θ)
    (mass : ∑ i ∈ u, ‖T (y i)‖^2 ≤ μ) :
    ‖vec (T*W*adjoint T)‖^2 ≤ 2*μ^2 + 2*θ := by
  have k := packet_image T u y
  have h : T*W*adjoint T = packet u (fun i => T (y i)) + T*(W-packet u y)*adjoint T := by
    rw [mul_sub,sub_mul,k]
    abel
  have l := (vec_right_contraction (T*(W-packet u y)) ((adjoint.norm_map T).le.trans con)).trans
    (vec_left_contraction con _)
  rw [h,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((packet_upper u _).trans mass) _) (by norm_num)) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) l 2).trans lo) (by norm_num))

end

/-! The spectral cut used for a covariance, retaining the positive lower bound on the selected eigenvalues. -/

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

-- Refine PowerGap.SpectralPeak.cut_top with a lower endpoint, so its range lies in that of W.
omit [FiniteDimensional ℝ E] in
theorem cut_positive (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ n*θ)
    (nn : ∀ i, 0 ≤ w₀ i) (trace : ∑ i, w₀ i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ n ∧ Separated u w₀ g ∧ (∀ i ∈ u, θ < w₀ i) ∧
      ∀ i ∉ u, w₀ i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => w₀ i-θ) gp
  let u : Finset ι := {i | θ+x < w₀ i}
  have low (i) (hi : i ∉ u) : w₀ i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ w₀ i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => by linarith [high i hi],fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ n*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, w₀ i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, w₀ i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ w₀ i-w₀ j) (le_abs_self _)

end

/-! Cut a positive covariance into a low-mass remainder and a small nearly invariant subspace of its range. -/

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

theorem packet_cut (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ σ) :
    ∃ (L : Submodule ℝ E) (u : Finset (Fin (finrank ℝ E))) (y : Fin (finrank ℝ E) → E),
      finrank ℝ L ≤ n ∧ L ≤ W.toLinearMap.range ∧ Fixed s A₀ L.starProjection σ ∧
      Decomposes W univ y ∧ (∑ i, ‖y i‖^2 ≤ 1) ∧ (∀ i ∈ u, y i ∈ L) ∧
      ‖vec (W-packet u y)‖^2 ≤ θ+(finrank ℝ E:ℝ)*g := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,sz,sep,hi,lo⟩ := cut_positive gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  refine ⟨axis f u,u,weighted f l,(axis_rank _ _).le.trans sz,?_,?_,decomp_diag d nn,
    ?_,?_,packet_low d nn lo (by positivity) tr⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi'⟩,rfl⟩
    refine ⟨(l i)⁻¹ • f i,?_⟩
    change W _ = f i
    rw [map_smul,d.eval,inv_smul_smul₀ (pos.trans (hi _ hi')).ne']
  · intro i hi'
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi')
    rw [Fintype.card_fin] at h
    exact h.trans fit
  · simp only [weighted_norm f nn]
    exact tr
  intro i h
  exact (axis f u).smul_mem _ (subset_span ⟨(⟨i,h⟩:u),rfl⟩)

end

/-! Orthogonal compression of both slots as a single contraction on the tensor product. -/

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

def clip (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (show (E ⊗[ℝ] E) →ₗ[ℝ] (E ⊗[ℝ] E) from
    { toFun := fun x => vec (squash Q x)
      map_add' := fun _ _ => by rw [map_add,vec_add]
      map_smul' := fun _ _ => by rw [map_smul,vec_smul,RingHom.id_apply] }).toContinuousLinearMap

theorem clip_apply (Q : Submodule ℝ E) (x : E ⊗[ℝ] E) :
    clip Q x = vec (squash Q x) := rfl

theorem clip_norm (Q : Submodule ℝ E) : ‖clip Q‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,clip_apply]
  change ‖vec (Q.starProjection*mat x*Q.starProjection)‖ ≤ _
  exact (vec_right_contraction _ Q.starProjection_norm_le).trans
    ((left_hs Q _).trans_eq (by rw [vec_mat]))

theorem clip_adjoint (Q : Submodule ℝ E) : adjoint (clip Q) = clip Q := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪clip Q x,y⟫ = ⟪x,clip Q y⟫
  rw [clip_apply,clip_apply]
  conv => lhs; rhs; rw [← vec_mat y]
  conv => rhs; lhs; rw [← vec_mat x]
  rw [vec_trace,vec_trace]
  change realTr (adjoint (Q.starProjection*mat x*Q.starProjection)*mat y) =
    realTr (adjoint (mat x)*(Q.starProjection*mat y*Q.starProjection))
  rw [transpose_mul,transpose_mul,proj_adj,mul_assoc,realTr_comm Q.starProjection]
  simp only [mul_assoc]

end

/-! Compression of a supported harmonic covariance. No assumptions about its partial traces are needed. -/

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

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I] {g θ : ℝ}

theorem Selected.compress_pair (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y))
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (↑(t^(indexDim-220000*Θ.v+3992*Θ.u):ℕ):ℝ)*θ)
    (fit : ((finrank ℝ E:ℝ)^2)^2*(g⁻¹*ε) ≤ σ)
    (sp : 0 ≤ σ) (small : 4*σ ≤ testScale t * rankTime t k η i) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤
      2*(171*((power t (110000*Θ.v-22000*Θ.u))⁻¹)^2)^2 + 2*(θ+(finrank ℝ E:ℝ)^2*g) := by
  have dim : (finrank ℝ (E ⊗[ℝ] E):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨L,q,y,rk,ran,near,dec,size,mem,low⟩ :=
    packet_cut cov fix pos gp pay (σ:=σ) (by rwa [dim])
  have h : ∀ x ∈ L, PairHarmonic J K x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact harm w
  have m : ∀ x ∈ L, Pᗮ.starProjection * mat x = mat x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact supp w
  have price : ∑ i ∈ q, ‖y i‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ q) (fun _ _ _ => sq_nonneg _)).trans size
  obtain ⟨left,right⟩ := d.pair_slots z le_rfl stop ext dec size fix fee (subset_univ q)
  rw [dim] at low
  have u₀ := d.pair_mass z stop rk near sp small h m mem price zero_lt_one Cᗮ
    (by rwa [mul_one]) (by rwa [mul_one])
  rw [mul_one] at u₀
  have w := compress_packet (clip_norm Cᗮ) low u₀
  rwa [clip_adjoint] at w

end

/-! The exponential tolerance for the two-slot covariance leaves room for the spectral cut. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ} {d a m h θ : ℝ}

def pairScale (t : ℕ) := tower t 100

omit Θ in
theorem pair_room (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) :
    80000 ≤ pairScale t ∧ power t indexDim ≤ pairScale t ∧
      (pairScale t)^11 ≤ testScale t := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,tower_raise b (by decide) (by omega)⟩
  have e : t^indexDim ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold power pairScale tower
  exact_mod_cast e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (100:ℕ))))

theorem pair_budget (big : 80000 ≤ a) (dim : d ≤ a) (hi : a^11 ≤ m)
    (price : 0 < h) (room : h ≤ d) (time : 0 ≤ θ) :
    d*(a*θ) ≤ m^4*θ ∧ (d^2)^2*(((a^5)⁻¹)⁻¹*(a*θ)) ≤ a^10*θ ∧
      4*(a^10*θ) ≤ m*θ ∧ d^2*(a^5)⁻¹ ≤ h⁻¹ := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have low : a ≤ m := (le_self_pow₀ one (by decide : 11 ≠ (0:ℕ))).trans hi
  have p := price.trans_le room
  have am := room.trans dim
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ time
    exact (mul_le_mul dim low ap.le (by linarith)).trans
      ((mul_le_mul_of_nonneg_right low (by linarith)).trans
        ((sq m).symm.le.trans (pow_le_pow_right₀ (one.trans low) (by decide))))
  · calc
      _ ≤ (a^2)^2*(a^5*(a*θ)) := by gcongr
      _ = _ := by ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith : 4 ≤ a)
      (by positivity : 0 ≤ a^10)).trans ((pow_succ' a 10).symm.le.trans hi)) time
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) price,one_mul]
  calc
    _ ≤ a^2*a := by gcongr
    _ = a^3 := by ring
    _ ≤ a^5 := pow_le_pow_right₀ one (by decide)

end

/-! Comparison of the fourth-moment loss with the spectral threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ}

theorem pair_save (big : 120000000 ≤ t) :
    2*(171*((power t (110000*Θ.v-22000*Θ.u))⁻¹)^2)^2 +
      2*((power t (indexDim-220000*Θ.v+3992*Θ.u))⁻¹ + (power t (indexDim-220000*Θ.v+3992*Θ.u))⁻¹) ≤ (power t (indexDim-220000*Θ.v+3992*Θ.u-1))⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have low := power_pos b (indexDim-220000*Θ.v+3992*Θ.u-1)
  have p := power_pos b (indexDim-220000*Θ.v+3992*Θ.u)
  have z : (2*(171:ℝ)^2) * power t (indexDim-220000*Θ.v+3992*Θ.u) ≤ (power t (110000*Θ.v-22000*Θ.u))^4 := by
    have fit : (2*(171:ℝ)^2) ≤ t := by exact_mod_cast (by omega : 2*171^2 ≤ t)
    refine (mul_le_mul_of_nonneg_right fit p.le).trans ?_
    unfold power
    rw [← Nat.cast_mul,← Nat.cast_pow,← pow_mul,← pow_succ']
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right tp (by have := Θ.shape;omega))
  have q : 5*power t (indexDim-220000*Θ.v+3992*Θ.u-1) ≤ power t (indexDim-220000*Θ.v+3992*Θ.u) := by
    unfold power
    rw [show (indexDim-220000*Θ.v+3992*Θ.u)=(indexDim-220000*Θ.v+3992*Θ.u-1)+1 by have := Θ.shape;omega,pow_succ' _ (indexDim-220000*Θ.v+3992*Θ.u-1),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 5 ≤ t)) low.le
  have a : 2*(171*((power t (110000*Θ.v-22000*Θ.u))⁻¹)^2)^2 ≤ (power t (indexDim-220000*Θ.v+3992*Θ.u))⁻¹ := by
    rw [mul_pow,← pow_mul,inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (pow_pos (power_pos b _) _) p,one_mul]
    exact z
  have c : 5*(power t (indexDim-220000*Θ.v+3992*Θ.u))⁻¹ ≤ (power t (indexDim-220000*Θ.v+3992*Θ.u-1))⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p low,one_mul]
    exact q
  linarith only [a,c]

end

/-! Uniform two-slot purity from the scalar data. One projection serves every eligible harmonic covariance. -/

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

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem Selected.pair_purity (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S
      (pairScale t * rankTime t k η i))
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t (indexDim-220000*Θ.v+3992*Θ.u-1))⁻¹ := by
  obtain ⟨big,dim,hi⟩ := pair_room z.big z.wide
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b (indexDim-220000*Θ.v+3992*Θ.u)
  have ap : 0 < pairScale t := by linarith
  have room := (power_mono b (by have := Θ.shape;omega : (indexDim-220000*Θ.v+3992*Θ.u) ≤ ((indexDim-160*Θ.u):ℕ))).trans
    (show power t (indexDim-160*Θ.u) ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨fee,fit,small,le⟩ := pair_budget big
    ((Nat.cast_le.mpr z.dim).trans dim) hi p room time
  have r := d.compress_pair z stop ext cov fix harm supp fee (inv_pos.mpr p)
    (inv_pos.mpr (pow_pos ap 5)) (mul_inv_cancel₀ p.ne').ge fit (by positivity) small
  exact r.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le)
    (by norm_num : (0:ℝ) ≤ 2))).trans (pair_save z.big))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Selection and the two-slot bound in a single statement with only the scalar data as input. -/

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

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem FieldData.pair_projection (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    ∃ u P C i, Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u))) ∧
      Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P ∧ RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^(indexDim-220000*Θ.v+4000*Θ.u) ∧
      Fixed (relatives u B) id P.starProjection (η*(tower t (220000*Θ.v-1360*Θ.u))^(k+1)) ∧
      Fixed (relatives u B) id C.starProjection (η*(tower t (220000*Θ.v-1360*Θ.u))^(k+1)) ∧
      ∀ S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E), Covariance S →
      Fixed (relatives u B) (fun U => congrIsometry U U) S
        (pairScale t * (η*(tower t (220000*Θ.v-1360*Θ.u))^k)) →
      (∀ y, PairHarmonic J K (S y)) →
      (∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) →
      ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t (indexDim-220000*Θ.v+3992*Θ.u-1))⁻¹ := by
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^(indexDim+3992*Θ.u))
  obtain ⟨C,a,w⟩ := d.enlarge z le_rfl stop
  obtain ⟨lo,hi⟩ := rank_range (k:=k) z.big z.room.2.1.le d.step.le
  have e := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  refine ⟨u,P,C,i,d.keep z.room.1 le_rfl d.same,d,a,w,
      fun _ h => (d.fixed _ h).trans hi,fun _ h => (a.fixed _ h).trans e,?_⟩
  intro S c fix h s₀
  exact d.pair_purity z stop a c (fun _ hv => (fix _ hv).trans
    (mul_le_mul_of_nonneg_left lo (tower_pos t 100).le)) h s₀

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The normalized mean of the conjugates of a low-rank projection is a covariance. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

def normalizedTilt (law : Law E) (P : Submodule ℝ E) (μ : ℝ) :=
  μ⁻¹ • law.mean (tilted P)

theorem trace_tilt (P : Submodule ℝ E) (U : Rot E) :
    realTr (tilted P U) ≤ (finrank ℝ P:ℝ) := by
  have h := tilted_test P U 1
  rw [mul_one,vec_trace,adjoint_one,one_mul] at h
  exact h.le.trans (tilted_rank P U)

theorem trace_tilt_mean (P : Submodule ℝ E) (law : Law E) :
    realTr (law.mean (tilted P)) ≤ (finrank ℝ P:ℝ) := by
  rw [Law.mean,map_sum]
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*(finrank ℝ P:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (trace_tilt _ _) (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

theorem tilt_cov (law : Law E) (mp : 0 < μ) (rk : (finrank ℝ P:ℝ) ≤ μ) :
    Covariance (normalizedTilt law P μ) := by
  constructor
  · intro x y
    have e : ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫ :=
      tilted_symmetric law P x y
    change ⟪normalizedTilt law P μ x,y⟫ = ⟪x,normalizedTilt law P μ y⟫
    rw [normalizedTilt,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,e]
  · intro x
    rw [real_inner_comm,normalizedTilt,smul_apply,real_inner_smul_right]
    apply mul_nonneg (by positivity)
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun i hi => mul_nonneg (law.pos i hi) (sq_nonneg _)
  intro b
  rw [← realTr_basis b,normalizedTilt,map_smul,smul_eq_mul,inv_mul_le_iff₀ mp,mul_one]
  exact (trace_tilt_mean P law).trans rk

end

/-! Move each current error into a position with small mean square outside a common projection. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

theorem tilt_shrink (law : Law E) (ap : 0 ≤ a)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ a*‖x‖^2)
    (T : E →L[ℝ] E) :
    law.mean (fun U => ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2) ≤ a*‖vec T‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  simp only [mul_assoc]
  rw [← tilted_average,pair_inner b,mat_vec,mat_vec,vec_norm b,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm]
  exact (q _ (proj_mem Qᗮ (T (b i)))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Qᗮ.norm_starProjection_apply_le _) 2) ap)

theorem mean_limit (mp : 0 < μ) (pay : μ*a*b ≤ 1) (bp : 0 < b)
    {x : E} (u : ⟪normalizedTilt law P μ x,x⟫ ≤ a*‖x‖^2) :
    ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2 := by
  rw [normalizedTilt,smul_apply,real_inner_smul_left,inv_mul_le_iff₀ mp,← mul_assoc] at u
  rw [← one_div]
  exact u.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ bp).mpr pay) (sq_nonneg _))

variable [DecidableEq (Rot E)]

theorem turn_pick (one : 1 ∈ D) (word : law.Short D n) (bp : 0 < b)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2)
    (T : E →L[ℝ] E) :
    ∃ U ∈ D^n, ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2*b ≤ ‖vec T‖^2 := by
  obtain ⟨U,h,e⟩ := short_min one word (fun V => ‖vec (tilted P V * Qᗮ.starProjection * T)‖^2)
  refine ⟨U,h,?_⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ bp).mp (e.trans (tilt_shrink law (by positivity) q T))

end

/-! Short averaging of conjugated projections with room for transporting the tests. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

omit [FiniteDimensional ℝ E] in
theorem orient_length (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) :
    (↑(j*n:ℕ):ℝ)*δ ≤ a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have p : 0 < a := by linarith
  rw [← one_div,le_div_iff₀ p,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ = j*(δ*a^4)*n/a := by field_simp
    _ ≤ 2*n/a := by gcongr
    _ ≤ 1*a^2 := by
      rw [div_le_iff₀ p,one_mul]
      exact (mul_le_mul (by nlinarith : 2 ≤ a^2) size (by positivity)
        (by positivity)).trans_eq rfl

variable [DecidableEq (Rot E)]

theorem orient_law (D : Finset (Rot E)) (big : 80000 ≤ a) (dp : 0 < δ)
    (size : (↑(l*(finrank ℝ E)^2+0+1:ℕ):ℝ) ≤ a)
    (sm : δ*a^4 ≤ 1) (box : 2+δ ≤ 2^l*δ) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ (q:ℝ)*δ ≤ a⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (δ*a^5) := by
  have p : 0 < a := by linarith
  have ep : 0 < δ*a^4 := by positivity
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp box lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  refine ⟨law,_,w,orient_length big dp size hi,?_⟩
  intro P V hv
  have m := tilted_fix P fix dp.le ep.le V hv
  have l := le_mul_of_one_le_right dp.le (one_le_pow₀ (show 1 ≤ a by linarith) (n:=4))
  have u : 8*(δ*a^4) ≤ δ*a^5 := by
    rw [pow_succ _ 4,← mul_assoc δ,mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) ep.le
  exact m.trans (by linarith only [l,u,mul_le_of_le_one_right dp.le sm])

end

/-! The covering cost for a finite projection law is below the scalar mesh. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ} {a b : ℝ}

theorem orient_count (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    (↑(t^(220000*Θ.v-1)*d^2+0+1:ℕ):ℝ) ≤ tower t (220000*Θ.v-1360*Θ.u) := by
  have h : 6000001 ≤ t := by omega
  obtain ⟨p,m,_⟩ := pair_room big wide
  have one : 2 ≤ pairScale t := by linarith
  have a := (show (d:ℝ) ≤ power t indexDim from Nat.cast_le.mpr dim).trans m
  have c := ((power_mono h (by have := Θ.shape;omega : (220000*Θ.v-1) ≤ (indexDim:ℕ)))).trans m
  have q : 1 ≤ pairScale t := by linarith
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
  calc
    _ ≤ pairScale t*(pairScale t)^2+1 :=
      add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
        (zero_le_one.trans q)) le_rfl
    _ ≤ pairScale t ^ 4 := by
      rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
      linarith only [one_le_pow₀ q (n:=3),
        mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
    _ ≤ _ := tower_raise h (by have := Θ.shape;omega) (by omega)

theorem orient_box (big : 120000000 ≤ t) (low : (tower t (220000*Θ.v-2))⁻¹ ≤ δ) (tiny : δ ≤ 1) :
    2+δ ≤ 2^(t^(220000*Θ.v-1))*δ := by
  have b : 6000001 ≤ t := by omega
  have p := tower_pos t (220000*Θ.v-2)
  have a : 3 ≤ tower t (220000*Θ.v-2) := le_trans (by norm_num) (tower_big b _ (by have := Θ.shape;omega))
  have r : (tower t (220000*Θ.v-2))^2 ≤ tower t (220000*Θ.v-1) := tower_raise b (by have := Θ.shape;omega) (by omega)
  have l : 3*tower t (220000*Θ.v-2) ≤ tower t (220000*Θ.v-1) :=
    (mul_le_mul_of_nonneg_right a p.le).trans ((sq _).symm.le.trans r)
  refine (by linarith : 2+δ ≤ 3).trans ?_
  exact ((le_mul_inv_iff₀ p).mpr l).trans
    (mul_le_mul_of_nonneg_left low (tower_pos _ _).le)

end

/-! Time available after reserving a fixed number of powers of the scalar mesh. -/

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

def clockAt (t : ℕ) (η : ℝ) (k : ℕ) := η*(tower t (220000*Θ.v-1360*Θ.u))^k

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem clock_add : clockAt t η (k+l) = clockAt t η k*(tower t (220000*Θ.v-1360*Θ.u))^l := by
  rw [clockAt,clockAt,pow_add,mul_assoc]

theorem FieldData.later (z : FieldData t p s B J K η) (stop : k ≤ t) :
    (tower t (220000*Θ.v-2))⁻¹ ≤ clockAt t η k ∧
    clockAt t η k ≤ η*tower t (220000*Θ.v-1340*Θ.u) ∧ clockAt t η k ≤ ((p:ℝ)^24)⁻¹ ∧
    clockAt t η k ≤ 1 := by
  have hi := z.big
  have m := z.room.2.1.le
  have a : clockAt t η k ≤ η*tower t (220000*Θ.v-1340*Θ.u) :=
    mul_le_mul_of_nonneg_left (tower_raise (by omega) (by have := Θ.shape;omega) stop) m
  have b := a.trans z.small
  exact ⟨z.low.trans (le_mul_of_one_le_right m (one_le_pow₀ (tower_one _ _))),
    a,b,b.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ((tower_one _ _).trans z.large)))⟩

theorem FieldData.positive (z : FieldData t p s B J K η) (k : ℕ) :
    0 < clockAt t η k := mul_pos z.room.2.1 (pow_pos (tower_pos _ _) _)

theorem FieldData.orient (z : FieldData t p s B J K η) (D : Finset (Rot E))
    (stop : k+4 ≤ t) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧
      (q:ℝ)*clockAt t η k ≤ (tower t (220000*Θ.v-1360*Θ.u))⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (clockAt t η (k+5)) := by
  have hi := z.big
  have l := (z.later stop).2.2.2
  rw [clock_add] at l ⊢
  have m := z.later (by omega : k ≤ t)
  exact orient_law D (tower_big (by omega) _ (by have := Θ.shape;omega)) (z.positive k)
    (orient_count z.big z.wide z.dim) l (orient_box z.big m.1 m.2.2.2)

end

/-! The exceptional space fixed by the common words controls every covariance at the preceding level. -/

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

theorem FieldData.clock_slot (z : FieldData t p s B J K η)
    (stop : k+1 ≤ t) (hard : Rigid D (fun U => op U) (t^(indexDim-360*Θ.u)) (η*tower t (220000*Θ.v-1340*Θ.u)))
    (cap : Captures D id (t^(indexDim-360*Θ.u)) (clockAt t η (k+1))
      ((tower t (220000*Θ.v-1360*Θ.u))⁻¹+(tower t (220000*Θ.v-1360*Θ.u))⁻¹) C)
    (cov : Covariance W) (fix : Fixed D id W (clockAt t η k))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 (indexDim-360*Θ.u))).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have t₀ := z.big
  have w := z.positive k
  have l := tower_pos t (220000*Θ.v-1360*Θ.u)
  obtain ⟨a,dim,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have e : testScale t ^12 ≤ tower t (220000*Θ.v-1360*Θ.u) := tower_raise (by omega) (by have := Θ.shape;omega) (by omega)
  obtain ⟨budget,pay⟩ := peak_budget a pos dim e w.le
  have q : Fixed D id W (testScale t ^4*clockAt t η k) :=
    fun _ hv => (fix _ hv).trans (le_mul_of_one_le_left w.le
      (one_le_pow₀ (show 1 ≤ testScale t by linarith)))
  rw [mul_comm (tower t (220000*Θ.v-1360*Θ.u)),← pow_one (tower t (220000*Θ.v-1360*Θ.u)),← clock_add] at budget
  have h := peak_control (C:=C) (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹)
    (δ:=3*((tower t (220000*Θ.v-1360*Θ.u))⁻¹+(tower t (220000*Θ.v-1360*Θ.u))⁻¹))
    cov q (by positivity) (by positivity) (peak_half big) budget
  refine (h ?_ x hx).trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  intro T cost moves v hv
  have sz := small_fixed hard (z.later stop).2.1
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) moves
  exact (cap.unit sz moves hv).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num)) (norm_nonneg _))

end

/-! Normalize by one plus the rank so the zero-dimensional defect is allowed. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem tilt_fit (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < d)
    (small : r*t^2 ≤ d) :
    ((r:ℝ)+1)*(3/(d:ℝ))*t ≤ 1 := by
  have tp : 0 < t := by omega
  have dp : 0 < d := by omega
  have u := (Nat.pow_le_pow_right tp (by have := Θ.shape;omega : 2 ≤ ((indexDim-160*Θ.u):ℕ))).trans high.le
  have v : 6*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.mul_le_mul_left r v
  have w : (r+1)*3*t ≤ d := by
    have z : (r+1)*3*t + (r+1)*3*t = r*(6*t)+6*t := by ring
    omega
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast w

theorem normalize_fix (h : Fixed D id (law.mean (tilted P)) δ) :
    Fixed D id (normalizedTilt law P ((finrank ℝ P:ℝ)+1)) δ := by
  intro U hu
  rw [normalizedTilt,commError_smul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (commError_nonneg _ _)
    (inv_le_one_of_one_le₀ (by simp))).trans (h _ hu)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! One common exceptional subspace permits iterated reductions of every small defect. -/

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

structure Turning (t p q : ℕ) (D T : Finset (Rot E)) (C : Submodule ℝ E)
    (δ : ℝ) : Prop where
  budget : (q:ℝ)*δ ≤ (tower t (220000*Θ.v-1360*Θ.u))⁻¹
  inWords : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u)) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ C, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  free : ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
    Fixed D id Q.starProjection δ →
      ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹*‖v‖
  drop : ∀ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E →
    ∀ W : E →L[ℝ] E, ∃ U ∈ D^q,
      ‖vec (tilted P U * Cᗮ.starProjection * W)‖^2*t ≤ ‖vec W‖^2

theorem FieldData.turning (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (stop : k+36 ≤ t) :
    ∃ q T C, Turning t p q (relatives u B) T C (clockAt t η k) := by
  obtain ⟨law,q,short,bound,fixed⟩ := z.orient (relatives u B) (by omega : k+4 ≤ t)
  obtain ⟨C,T,_,_,_,cap,sub,sep,card,h,e⟩ := z.words _ keep (k+5+1) (by omega)
  have m : clockAt t η k ≤ clockAt t η (k+5+1) := by
    rw [clock_add (k:=k) (l:=6)]
    exact le_mul_of_one_le_right (z.positive k).le (one_le_pow₀ (tower_one _ _))
  refine ⟨q,T,C,bound,sub,sep,card,h,
    fun Q rq fq => e Q rq (fun _ hh => (fq _ hh).trans m),?_⟩
  intro P rk W
  have cov := tilt_cov law (by positivity : (0:ℝ) < (finrank ℝ P:ℝ)+1)
    (by simp : (finrank ℝ P:ℝ) ≤ (finrank ℝ P:ℝ)+1)
  have tp : (0:ℝ) < t := by exact_mod_cast z.room.1
  have a := z.clock_slot (by omega : k+5+1 ≤ t) (z.rigid _ keep) cap cov
    (normalize_fix (fixed P))
  exact turn_pick (rel_one keep.2.1) short tp
    (fun x hx => mean_limit (by positivity) (tilt_fit z.big z.high rk) tp (a x hx)) W

end

/-! Combine quietness on the common subspace with one rotated record. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem quiet_pair (hx : ∀ v ∈ C, ‖X v-v‖ ≤ ε*‖v‖)
    (hy : ∀ v ∈ C, ‖Y v-v‖ ≤ ε*‖v‖) (p : 0 ≤ ε) :
    ‖(op X-op Y)*C.starProjection‖ ≤ 2*ε := by
  refine opNorm_le_bound _ (by positivity) (fun v => ?_)
  let w := C.starProjection v
  change ‖X w-Y w‖ ≤ _
  rw [← sub_sub_sub_cancel_right (X w) (Y w) w]
  have h := proj_mem C v
  exact (norm_sub_le _ _).trans ((add_le_add (hx w h) (hy w h)).trans (by
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.norm_starProjection_apply_le _) (by positivity)))

omit [DecidableEq (Rot E)] in
theorem end_record (r : ‖W-W*M‖ ≤ δ) (q : ‖W*C.starProjection‖ ≤ ε) :
    ‖W-W*(M*Cᗮ.starProjection)‖ ≤ δ+ε := by
  have e : W-W*(M*Cᗮ.starProjection) = (W-W*M)*Cᗮ.starProjection + W*C.starProjection := by
    rw [sub_mul,← mul_assoc,show Cᗮ.starProjection = 1-C.starProjection from
      C.starProjection_orthogonal, mul_sub W 1,mul_one]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Cᗮ.starProjection_norm_le).trans r)) q)

end

/-! Repeated rotated records leave a small common right factor. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

def Records (D : Finset (Rot E)) (q : ℕ) (P : Submodule ℝ E) (s : Finset I)
    (B : I → Rot E) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ V ∈ D^q, ∀ u ⊆ s, u.Nonempty →
    ∃ r, Shrink u r (2^l) ∧ ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (B x)-op (B y))-(op (B x)-op (B y))*tilted P V‖ ≤ ε

theorem Turning.repeat (h : Turning t p q D R C δ)
    (inc : ∀ x ∈ s, B x ∈ R) (ne : s.Nonempty)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (take : Records D q P s B l ε) (j : ℕ) :
    ∃ r, Shrink s r (2^(j*l)) ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ) ∧
      ∀ x ∈ r, ∀ y ∈ r, ‖(op (B x)-op (B y))-(op (B x)-op (B y))*X‖ ≤
        j*(ε+2*((p:ℝ)^6)⁻¹) := by
  induction j with
  | zero =>
    refine ⟨s,⟨Subset.rfl,ne,by simp⟩,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,X,xp,xm,xe⟩ := ih
    obtain ⟨V,hV,y⟩ := h.drop P rk X
    obtain ⟨r,ru,re⟩ := take V hV u us.1 us.2.1
    have rs := us.trans ru
    refine ⟨r,by rw [Nat.succ_mul,pow_add]; exact rs,tilted P V*Cᗮ.starProjection*X,?_,?_,?_⟩
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          Cᗮ.starProjection_norm_le).trans (tilted_bound _ _))))
    · rw [pow_succ' (t:ℝ) j,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right y (by positivity)).trans xm
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru.1 hx) w (ru.1 hw)) (end_record (re x hx w hw)
      (quiet_pair (h.quiet _ (inc _ (rs.1 hx))) (h.quiet _ (inc _ (rs.1 hw))) (by positivity)))

end

/-! Numerics for a fixed number of rotations. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

omit Θ in
theorem turn_small (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    4*(d:ℝ) ≤ (t:ℝ)^t := by
  suffices 4*d ≤ t^t by exact_mod_cast this
  have h := Nat.mul_le_mul (show 4 ≤ t by omega) dim
  rw [← pow_succ'] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) wide)

theorem turn_fee_fit (_big : 120000000 ≤ t) (fee : l ≤ d*t^(220000*Θ.v-4*Θ.u-1)) :
    t*l ≤ d*t^(220000*Θ.v-4*Θ.u) := by
  have h := Nat.mul_le_mul (show t ≤ t by omega) fee
  rw [show (220000*Θ.v-4*Θ.u)=(220000*Θ.v-4*Θ.u-1)+1 by have := Θ.shape;omega]
  rwa [mul_left_comm t,← pow_succ'] at h

theorem turn_close (big : 120000000 ≤ t) (m : (t:ℝ) ≤ p) :
    2*((↑(t:ℕ):ℝ)*(((t:ℝ)^2)⁻¹+2*((p:ℝ)^6)⁻¹)) ≤ 1/20000 := by
  have g : (120000000:ℝ) ≤ t := by exact_mod_cast big
  have tp : 0 < (t:ℝ) := by linarith
  have l : ((p:ℝ)^6)⁻¹ ≤ ((t:ℝ)^2)⁻¹ :=
    inv_anti₀ (by positivity) ((pow_le_pow_left₀ tp.le m 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  calc
    _ ≤ 2*((t:ℝ)*(((t:ℝ)^2)⁻¹+2*((t:ℝ)^2)⁻¹)) := by
      gcongr
    _ = 6/(t:ℝ) := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ tp]; linarith

end

/-! An inexpensive record for each rotation contradicts separation. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem factor_close (tp : 0 < t)
    (size : 4*(finrank ℝ E:ℝ) ≤ (t:ℝ)^j)
    (drop : ‖vec M‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ))
    (rec : ‖W-W*M‖ ≤ ε) : ‖W‖ ≤ 2*ε := by
  have sm : ‖vec M‖^2 ≤ 1/4 := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (t:ℝ)^j)]
    linarith only [drop,size]
  have m : ‖M‖ ≤ 1/2 := (norm_lt_vec M).trans (by nlinarith only [sm])
  have h := (norm_mul_le W M).trans (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  linarith only [rec,h,norm_sub_norm_le W (W*M)]

theorem Turning.no_records (h : Turning t p q D R C δ)
    (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim) (m : (t:ℝ) ≤ p)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (fee : l ≤ finrank ℝ E*t^(220000*Θ.v-4*Θ.u-1))
    (take : Records D q P R.attach Subtype.val l (((t:ℝ)^2)⁻¹)) : False := by
  have many := h.many
  have ne : R.attach.Nonempty := Finset.card_pos.mp (by rw [card_attach]; exact (Nat.zero_le _).trans_lt many)
  obtain ⟨r,kp,M,_,drop,rec⟩ := h.repeat (fun x _ => x.property) ne rk take t
  have one : r.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply Subtype.ext
    by_contra e
    exact (h.apart x x.property y y.property e).not_ge
      ((factor_close (by omega) (turn_small big wide dim) drop (rec _ hx _ hy)).trans (turn_close big m))
  have small := kp.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (turn_fee_fit big fee)))
  rw [card_attach] at small
  exact many.not_ge (small.trans (mul_le_of_le_one_right (Nat.zero_le _) one))

end

/-! Letters in a common cell already agree on the bad part of a rotated probe. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E}

theorem Turning.rotated (h : Turning t p q D R C δ)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (f : Fixed D id P.starProjection δ)
    (w : Z ∈ D^q) (x : X ∈ R) (y : Y ∈ R) (v : E) (hv : v ∈ P) :
    ‖((X*Z)⁻¹*(Y*Z)) v-v‖ ≤ 14*(tower t (220000*Θ.v-1360*Θ.u))⁻¹*‖v‖ := by
  have c : commError P.starProjection Z ≤ (tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
    rw [commError_as_conjugate]
    exact (stable_word f w).trans h.budget
  have a := proj_motion c hv
  have b := quiet_pair (h.free _ rk f _ y) (h.free _ rk f _ x)
    (show 0 ≤ 5*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ from mul_nonneg (by norm_num)
      (inv_nonneg.mpr (tower_pos _ _).le))
  let W := op Y-op X
  have g : ‖W‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have s := ((W*P.starProjection).le_opNorm (Z v)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [Z.norm_map] at s
  have l := (W.le_opNorm (Pᗮ.starProjection (Z v))).trans
    (mul_le_mul g a (norm_nonneg _) (by norm_num))
  rw [← (X*Z).norm_map,map_sub]
  change ‖(X*Z) ((X*Z).symm ((Y*Z) v))-(X*Z) v‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖W (Z v)‖ ≤ _
  rw [← starProjection_add_starProjection_orthogonal (K:=P) (Z v),map_add]
  exact (norm_add_le _ _).trans ((add_le_add s l).trans (by
    have z := mul_nonneg (inv_nonneg.mpr (tower_pos t (220000*Θ.v-1360*Θ.u)).le) (norm_nonneg v)
    linarith only [z]))

end

end Moving
end Front
end BGT.Gap.Power.Rotations
