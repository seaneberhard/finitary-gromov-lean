/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwoScreens

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The Hilbert–Schmidt norm of the weight Gram matrix controls every mixture. -/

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

def GramCost (c : B₀ → A₀ → ℝ) (a : ℝ) : Prop :=
  (∑ i, ∑ k, (∑ j, c j i*c j k)^2) ≤ a^2

omit [FiniteDimensional ℝ E] in
theorem GramCost.vectors {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, c j i • x i) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  let f := fun v : A₀ × A₀ => ∑ j, c j v.1*c j v.2
  let g := fun v : A₀ × A₀ => ⟪x v.1,x v.2⟫
  have v : ∑ j, ‖y j‖^2 = ∑ u, f u*g u := by
    rw [Fintype.sum_prod_type]
    simp only [f,g,sum_mul]
    simp_rw [show ∀ i, (∑ k, ∑ j, c j i*c j k*⟪x i,x k⟫) =
        ∑ j, ∑ k, c j i*c j k*⟪x i,x k⟫ from fun _ => sum_comm]
    rw [sum_comm (f:=fun i j => ∑ k, c j i * c j k * ⟪x i,x k⟫)]
    refine sum_congr rfl fun j _ => ?_
    rw [e,← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [real_inner_comm (x i) (x k)]; ring
  have u : ∑ z, f z^2 ≤ a^2 := by rw [Fintype.sum_prod_type]; exact h
  have w : ∑ z, g z^2 ≤ (∑ i, ‖x i‖^2)^2 := by
    rw [Fintype.sum_prod_type,sq (∑ i, ‖x i‖^2),sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => sq_inner_bound _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [v,mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans (mul_le_mul u w (by positivity) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem GramCost.combine {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Each single-slot marginal gains a square root of the original purity. -/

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

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem TwoIndex.gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    GramCost (columns o b₀ u) (‖raw (groupedRows (h.source b₀ u))‖) := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ l, columns o b₀ u l r * columns o b₀ u l s := by
    trans ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫
    · simp only [groupedRows, PiLp.inner_apply, TwoIndex.source, pack_inner]
      rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [columns]
    rw [← b₀.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (u ((splitSet o D₀).symm (a,s))) (b₀ k)]
  unfold GramCost
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [he])

theorem TwoIndex.slots_tight (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (‖raw (groupedRows (h.source b₀ u))‖*a) := by
  have v := h.gram b₀ u
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) (norm_nonneg _) ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) (norm_nonneg _))
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) (norm_nonneg _) ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) (norm_nonneg _))
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! Retain cubic mass when an orthogonal projection keeps at least half the energy. -/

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

theorem weighted_pair {x : A₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ → E}
    (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, z j = ∑ i, c j i • x i) :
    (∑ j, ⟪z j,y j⟫)^2 ≤ ‖raw x‖*‖raw y‖ := by
  have eq : ∑ j, ⟪z j,y j⟫ = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact real_inner_le_norm (raw x) (raw y)

theorem Mixing.recover {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (gain : a ≤ 2*(∑ p, ⟪z p,y p⟫)) (pos : 0 < a) :
    a^3 ≤ 16*(Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  have e : ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
    intro j
    ext k
    rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  have eq : (∑ j, ⟪groupedRows z j,groupedRows y j⟫) = ∑ p, ⟪z p,y p⟫ := by
    rw [Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply]
  have w := weighted_pair (y:=groupedRows y) h.weights e
  rw [eq] at w
  have m := (pow_le_pow_left₀ pos.le gain 2)
  rw [mul_pow] at m
  have m' := m.trans (mul_le_mul_of_nonneg_left w (sq_nonneg 2))
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (2^2*(‖raw (groupedRows x)‖*‖raw (groupedRows y)‖))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) m' 2
    _ = 16*(‖raw (groupedRows x)‖^2*‖raw (groupedRows y)‖^2) := by ring
    _ ≤ 16*(a*((Fintype.card C₀:ℝ)*‖raw y‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul balance (trace_loss y) (sq_nonneg _) pos.le) (by norm_num)
    _ = _ := by ring

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
