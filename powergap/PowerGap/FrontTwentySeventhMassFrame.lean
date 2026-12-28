/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwoScreens
public import PowerGap.FrontTwentySeventhMassTravel
public import PowerGap.FrontTwentySeventhMassSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A gap for the spectral projection and its motion allowance. -/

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

variable {τ d : ℝ}

theorem mass_margin (dp : 0 < d) (dim : d ≤ τ)
    (q : 1 ≤ b*τ) :
    2*b/d + d^2*(τ^4)⁻¹ ≤ b*(3/d) := by
  have tp := dp.trans_le dim
  have a : d^3 ≤ b*τ^4 := calc
    _ ≤ τ^3 := pow_le_pow_left₀ dp.le dim _
    _ ≤ b*τ*τ^3 := le_mul_of_one_le_left (by positivity) q
    _ = _ := by ring
  have x : d^2*(τ^4)⁻¹ ≤ b/d := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) dp,← pow_succ]
    exact a
  linarith only [x,show 2*b/d+b/d=b*(3/d) by ring]

theorem mass_motion (h : 80000 ≤ τ) (dp : 0 < d) (dim : d ≤ τ) (nn : 0 ≤ δ) :
    40*δ+2*(d^4*(((τ^4)⁻¹)⁻¹*(40*δ))) ≤ τ^20*δ := by
  have tp : 1 ≤ τ := by linarith
  rw [inv_inv]
  refine le_trans (b:=40*δ+2*(τ^4*(τ^4*(40*δ)))) (by gcongr) ?_
  rw [show 40*δ+2*(τ^4*(τ^4*(40*δ))) = (40+80*τ^8)*δ by ring]
  refine mul_le_mul_of_nonneg_right ?_ nn
  have p := one_le_pow₀ tp (n:=8)
  calc
    _ ≤ τ*τ^8 := by nlinarith only [p,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ τ^8)]
    _ ≤ τ^20 := by rw [← pow_succ'];exact pow_le_pow_right₀ tp (by decide)

theorem mass_high (dp : 0 < d) (bp : 0 < b) (eq : b^2 = a) (u : a ≤ 1)
    (low : d*μ ≤ a^2) : 2*μ ≤ 2*b/d*a := by
  have v : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (u.trans_eq (by norm_num))) zero_le_one
  have ab : a ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le v
  have p := (sq_nonneg b).trans_eq eq
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  nlinarith only [low,mul_le_mul_of_nonneg_right ab p]

end

/-! Bound a matrix by applying the squared Gram estimate once more. -/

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

def pairWeight (w : B₀ → A₀ → ℝ) (j k : B₀) := ∑ i, w j i * w k i

def TwiceBound (w : B₀ → A₀ → ℝ) (b : ℝ) : Prop :=
  GramCost (pairWeight w) (b^2)

omit [FiniteDimensional ℝ E] in
theorem frame_pair (w : B₀ → A₀ → ℝ) (x : A₀ → E) (y : B₀ → E) :
    (∑ j, ⟪y j, ∑ i, w j i • x i⟫) =
      ∑ i, ⟪x i, ∑ j, w j i • y j⟫ := by
  simp only [inner_sum, real_inner_smul_right]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_twice (w : B₀ → A₀ → ℝ) (y : B₀ → E) (j : B₀) :
    (∑ i, w j i • ∑ k, w k i • y k) = ∑ k, pairWeight w j k • y k := by
  simp only [pairWeight, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [sum_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_young (b : ℝ) (x y : A₀ → E) :
    2*b*(∑ i, ⟪x i,y i⟫) ≤ b^2*(∑ i, ‖x i‖^2) + ∑ i, ‖y i‖^2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := sq_nonneg ‖b • x i - y i‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.vectors {w : B₀ → A₀ → ℝ} (h : TwiceBound w b)
    (p : 0 < b) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, w j i • x i) :
    ∑ j, ‖y j‖^2 ≤ b*(∑ i, ‖x i‖^2) := by
  let v := fun i => ∑ j, w j i • y j
  let q := fun j => ∑ i, w j i • v i
  have vk : ∑ i, ‖v i‖^2 ≤ b*(∑ j, ‖y j‖^2) := by
    have est := GramCost.vectors (c:=pairWeight w) (a:=b^2) h (sq_nonneg b)
      (x:=y) (y:=q) (frame_twice w y)
    have r : (∑ j, ⟪y j,q j⟫) = ∑ i, ‖v i‖^2 := by
      rw [show (∑ j, ⟪y j,q j⟫) = ∑ i, ⟪v i,v i⟫ from frame_pair w v y]
      simp only [real_inner_self_eq_norm_sq]
    have f := frame_young b y q
    rw [r] at f
    apply le_of_mul_le_mul_left _ p
    nlinarith only [f,est]
  have r : (∑ i, ⟪x i,v i⟫) = ∑ j, ‖y j‖^2 := by
    rw [show (∑ i, ⟪x i,v i⟫) = ∑ j, ⟪y j,∑ i, w j i • x i⟫ from (frame_pair w x y).symm]
    simp only [← e, real_inner_self_eq_norm_sq]
  have f := frame_young b x v
  rw [r] at f
  apply le_of_mul_le_mul_left _ p
  nlinarith only [f,vk]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.combine {c : B₀ → A₀ → ℝ} (h : TwiceBound c a)
    (p : 0 < a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Apply the estimate to the grouped rows of the first contraction. -/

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

theorem twiceBound_of_gram {w : B₀ → A₀ → ℝ} {x : A₀ → E} {y : B₀ → E}
    (h : ∀ i l, ⟪x i,x l⟫ = ∑ k, w k i*w k l)
    (e : ∀ j, y j = ∑ i, w j i • x i) (cost : ‖raw y‖ ≤ b^2) :
    TwiceBound w b := by
  have eq (j s : B₀) : ⟪y j,y s⟫ = ∑ k, pairWeight w k j * pairWeight w k s := by
    rw [e, e]
    simp only [sum_inner, real_inner_smul_left]
    simp only [inner_sum, real_inner_smul_right, h, mul_sum]
    simp_rw [show ∀ i, (∑ l, ∑ k, w j i * (w s l * (w k i * w k l))) =
      ∑ k, ∑ l, w j i * (w s l * (w k i * w k l)) from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [pairWeight,pairWeight,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  unfold TwiceBound GramCost
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) cost 2)
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [eq])

omit [FiniteDimensional ℝ E] in
theorem Mixing.grouped {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) :
    ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
  intro j
  ext k
  rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
  exact h.formula j k

theorem TwoIndex.pair_gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ j, ‖u j‖^2 ≤ 1)
    (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2) :
    TwiceBound (columns o b₀ u) b := by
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
  exact twiceBound_of_gram he (h.mixing b₀ en).grouped cost

theorem TwoIndex.slots_twice (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bp : 0 < b) (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2)
    (en : ∑ j, ‖u j‖^2 ≤ 1) (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (b*a) := by
  have v := h.pair_gram b₀ en cost
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) bp ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) bp.le)
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) bp ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) bp.le)
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
