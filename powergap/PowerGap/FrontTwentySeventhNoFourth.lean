/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhThreeMass

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Exact scaling of the variance terms, the first covariance and the displacement. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {v : C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem scale_energy (r : ℝ) (v : C₀ → E) :
    ∑ i, ‖r • v i‖^2 = r^2 * ∑ i, ‖v i‖^2 := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem FrameBound.scale (h : FrameBound v a) (r : ℝ) :
    FrameBound (fun i => r • v i) (r^2*a) := by
  intro y
  simp only [real_inner_smul_left,mul_pow,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [Fintype C₀] in
theorem scale_purity (e : C₀ ≃ A₀ × B₀) (v : C₀ → E) (r : ℝ) :
    purity e (fun i => r • v i) = (r^2)^2 * purity e v := by
  let w : C₀ → E := fun i => r • v i
  have a (j : A₀ × A₀) : mixedRows e w w j = r^2 • mixedRows e v v j := by
    rw [mixedRows,mixedRows,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,TensorProduct.smul_tmul,tmul_smul,smul_smul,sq]
  rw [← mixedMass_self,← mixedMass_self e v,mixedMass,mixedMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [a,norm_smul,mul_pow,Real.norm_of_nonneg (sq_nonneg _)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq D₀]
    {b₀ : OrthonormalBasis D₀ ℝ E} {u : (Ω → D₀) → E} {D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem Steady.scale (h : Steady D b₀ u δ) (p : 0 ≤ a) :
    Steady D b₀ (fun i => a • u i) (a*δ) := by
  have e : pack (rowBasis Ω D₀) (fun i => a • u i) = a • pack (rowBasis Ω D₀) u := by
    simp only [pack,TensorProduct.smul_tmul,tmul_smul,smul_sum]
  intro U hu
  rw [motion,e,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h U hu) p

end

/-! Renormalization after the two contractions, with explicit allowance for the mass lost. -/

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

theorem normalization {m c : ℝ} (p : 0 < c) (h : 1 ≤ c*m) :
    ∃ r : ℝ, 0 < r ∧ r^2*m = 1 ∧ r^2 ≤ c := by
  have mp : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le h) p.le
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt mp.le,inv_mul_cancel₀ mp.ne']
  rw [inv_pow,Real.sq_sqrt mp.le,← one_div,div_le_iff₀ mp]
  exact h

theorem normalization_margin (big : 120000000 ≤ t) :
    power t 44355000 * invPower t 44405000 ≤ 1/8 ∧
    invPower t 44405000 ≤ invPower t 44354699 := by
  have b : 6000001 ≤ t := by omega
  exact ⟨(power_inv_bound b (by decide : 44355000+1 ≤ 44405000)).trans
    ((invPower_tiny b le_rfl).trans (by norm_num)),invPower_mono b (by decide)⟩

end

/-! Cardinality of a three-slot index set. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem ThreeIndex.card (w : ThreeIndex i₀ j₀ k₀) : Fintype.card Ω = 3 := by
  have e : univ = ({i₀,j₀,k₀} : Finset Ω) := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact w.all x
  rw [← card_univ,e]
  simp [w.ab,w.ac,w.bc]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
