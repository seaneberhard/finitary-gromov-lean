/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhOneSlot

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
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

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
