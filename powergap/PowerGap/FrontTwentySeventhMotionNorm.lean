/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhBandAction
public import PowerGap.FrontSieveBlockAscent

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Simultaneous correction with a uniform exponential accuracy. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open scoped Classical

def cellRadius (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (10^11*dR E^5)⁻¹

omit [FiniteDimensional ℝ E] in
theorem cell_small (p : 1 ≤ dR E) (h : δ ≤ cellRadius E) :
    4*dR E^5*δ ≤ 1 ∧ δ ≤ 1/10^10 := by
  have g : 1 ≤ dR E^5 := one_le_pow₀ p
  have a : (10:ℝ)^11*dR E^5 * δ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity),one_div];exact h
  have z : (10:ℝ)^10 ≤ 10^11*dR E^5 := by linarith only [g]
  refine ⟨by linarith only [a],h.trans (by rw [one_div];exact inv_anti₀ (by norm_num) z)⟩

theorem small_band_action (p : 0 < dR E) (v : commError (op X) Y ≤ δ)
    (h : 8*dR E^5*δ ≤ a) (sm : a < 1) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) Y g (2*a) := by
  have l (z : Set ℝ) := band_correct ((band_comm p v z).trans h) sm
  choose g hg using l
  exact ⟨g,hg⟩

omit [FiniteDimensional ℝ E] in
theorem conjugate_distance (X Y Z : Rot E) :
    commError (op X) (Z⁻¹*Y) = ‖op (Z*X*Z⁻¹) - op (Y*X*Y⁻¹)‖ := by
  rw [commError_as_conjugate,← map_mul,← map_mul,← op_left Z,← op_right Z⁻¹ (op Z * _),
    mul_sub,sub_mul]
  simp only [← map_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel,mul_one]

end

/-! For a cell of conjugators all relative elements have accurate block actions. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical

theorem FieldDesign.cell_action (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231937) X)
    (y : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231937) Y)
    (r : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231937) Z)
    (h : ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) (Z⁻¹*Y) g (2*(tower t 26235270)⁻¹) := by
  have a := height_factor z.big (le_refl (heightN t 26231937)) (by decide)
    (by decide : 26231937 < 26232603) (by decide : 2 ≤ 80000)
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  rw [← conjugate_distance] at h
  obtain ⟨u,w⟩ := cell_small d h
  have c := m.turn_tiny z (v.weaken (by omega) (Subset.refl _))
    ((r.inv.mul y).weaken (by omega) (Subset.refl _)) u w
  have fee := dim_fee z.big z.dim (by decide : 3 < 26235270)
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  apply small_band_action (zero_lt_one.trans_le d) c (inv_fee z.big (by decide) fee)
  exact inv_lt_one_of_one_lt₀ ((by norm_num : (1:ℝ)<80000).trans_le
    (tower_big (by have := z.big;omega) _ (by decide)))

end

/-! Orthogonality and coordinates of the spectral summands. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

omit [FiniteDimensional ℝ E] in
theorem band_axis (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (i : ι) :
    e i ∈ axis e (bandSet π₀ (π₀ i)) :=
  subset_span ⟨(⟨i,(band_point _ _ _).mpr rfl⟩ : bandSet π₀ (π₀ i)),rfl⟩

theorem band_orthogonal (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    {b c : κ} (h : b ≠ c) :
    axis e (bandSet π₀ b) ≤ (axis e (bandSet π₀ c))ᗮ := by
  classical
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change e i ∈ (axis e (bandSet π₀ c))ᗮ
  rw [← starProjection_apply_eq_zero_iff,axis_proj]
  have w : i.val ∉ bandSet π₀ c := fun v => h
    (((band_point _ _ _).mp i.prop).symm.trans ((band_point _ _ _).mp v))
  rw [ite_eq_right w,zero_smul]

theorem down_orthogonal (h : v ∈ Pᗮ) :
    down P.subtypeₗᵢ v = 0 := by
  have a : ⟪down P.subtypeₗᵢ v,down P.subtypeₗᵢ v⟫ = 0 := by
    rw [down,adjoint_inner_right]
    exact h _ (down P.subtypeₗᵢ v).prop
  exact inner_self_eq_zero.mp a

omit [FiniteDimensional ℝ E] in
theorem band_vanish (e : OrthonormalBasis ι ℝ E) (h : u₀ ∉ bandIds π₀)
    (v : axis e (bandSet π₀ u₀)) : v = 0 := by
  suffices s : axis e (bandSet π₀ u₀) ≤ ⊥ by
    exact Subtype.ext (show (v:E) = 0 from s v.prop)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact False.elim (h (((band_point _ _ _).mp i.prop) ▸ band_mem π₀ i))

end

/-! The orthogonal direct sum of the individual band actions. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

def bandOp (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (g : BandGroup e π₀) : E →L[ℝ] E :=
  ∑ b ∈ bandIds π₀, liftOp (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b))

theorem band_op_on (g : BandGroup e π₀) (b : κ) (v : axis e (bandSet π₀ b)) :
    bandOp e π₀ g (v:E) = (g b v:E) := by
  by_cases t : b ∈ bandIds π₀
  · rw [bandOp,sum_apply,sum_eq_single_of_mem b t]
    · exact lift_on (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b)) v
    intro c _ n
    rw [lift_apply,down_orthogonal (band_orthogonal e π₀ (Ne.symm n) v.prop),map_zero,map_zero]
  rw [band_vanish e t v]
  simp

theorem band_op_mul (g h : BandGroup e π₀) :
    bandOp e π₀ (g*h) = bandOp e π₀ g*bandOp e π₀ h := by
  apply basis_ext e
  intro i
  let v : axis e (bandSet π₀ (π₀ i)) := ⟨e i,band_axis e π₀ i⟩
  change bandOp e π₀ (g*h) (v:E) = bandOp e π₀ g (bandOp e π₀ h (v:E))
  rw [band_op_on,band_op_on,band_op_on]
  rfl

theorem band_op_one (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    bandOp e π₀ 1 = 1 := by
  apply basis_ext e
  intro i
  exact band_op_on (e:=e) (π₀:=π₀) 1 (π₀ i) ⟨e i,band_axis e π₀ i⟩

theorem band_op_rev (g : BandGroup e π₀) :
    bandOp e π₀ g⁻¹ = adjoint (bandOp e π₀ g) := by
  simp only [bandOp,map_sum,lift_adjoint,reverse_adj,Pi.inv_apply]

end

/-! Real coordinates for the block counting theorem. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

def chart (e : OrthonormalBasis ι ℝ E) (v : E) (i : ι) := ⟪e i,v⟫

def rowMatrix (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => ⟪e i,M (e j)⟫

omit [FiniteDimensional ℝ E] in
theorem chart_sub (e : OrthonormalBasis ι ℝ E) (x y : E) :
    chart e x - chart e y = chart e (x-y) := by
  ext i
  exact (inner_sub_right _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem mag_chart (e : OrthonormalBasis ι ℝ E) (v : E) :
    mag (chart e v) = ‖v‖ := by
  apply (sq_eq_sq₀ (mag_nn _) (norm_nonneg _)).mp
  rw [mag_sq,dotProduct,← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  rw [chart,real_inner_comm v]

omit [FiniteDimensional ℝ E] in
theorem chart_surj (e : OrthonormalBasis ι ℝ E) (u : ι → ℝ) :
    ∃ v : E, chart e v = u := by
  classical
  refine ⟨∑ i, u i • e i,?_⟩
  ext i
  simp [chart,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]

omit [FiniteDimensional ℝ E] in
theorem row_action (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) (v : E) :
    rowMatrix e M *ᵥ chart e v = chart e (M v) := by
  ext i
  change (∑ j, ⟪e i,M (e j)⟫ * ⟪e j,v⟫) = ⟪e i,M v⟫
  conv => rhs; rw [← e.sum_repr' v,map_sum,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,real_inner_smul_right,mul_comm]

end

/-! Real block action compatible with the finite ascent theorem. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

omit [FiniteDimensional ℝ E] in
theorem row_mul (e : OrthonormalBasis ι ℝ E) (M N : E →L[ℝ] E) :
    rowMatrix e (M*N) = rowMatrix e M * rowMatrix e N := by
  ext i j
  exact (congrFun (row_action e M (N (e j))) i).symm

omit [FiniteDimensional ℝ E] in
theorem row_one [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) : rowMatrix e 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact (orthonormal_iff_ite.mp e.orthonormal) _ _

theorem row_reverse (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) :
    rowMatrix e (adjoint M) = (rowMatrix e M)ᵀ := by
  ext i j
  rw [transpose_apply,rowMatrix,rowMatrix,adjoint_inner_right,real_inner_comm]

def bandMotion [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    RealBlocks.Motion (BandGroup e π₀) ι where
  act g := rowMatrix e (bandOp e π₀ g)
  mul g h := by rw [band_op_mul,row_mul]
  id := by rw [band_op_one,row_one]
  inv g := by rw [band_op_rev,row_reverse]

theorem chart_axis (e : OrthonormalBasis ι ℝ E) (s : Finset ι) (v : E) :
    On s (chart e v) ↔ v ∈ axis e s := by
  classical
  constructor
  · intro h
    rw [← e.sum_repr' v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (subset_span ⟨(⟨i,hi⟩:s),rfl⟩)
    have z : ⟪e i,v⟫ = 0 := h _ hi
    rw [z,zero_smul];exact zero_mem _
  · intro h i hi
    unfold chart
    have a := inner_starProjection_left_eq_right (axis e s) (e i) v
    rwa [axis_proj,ite_eq_right hi,zero_smul,inner_zero_left,
      starProjection_eq_self_iff.mpr h,eq_comm] at a

end

/-! The stable coordinates and exact restriction of the operator distance. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

theorem motion_chart (g : BandGroup e π₀) (v : E) :
    (bandMotion e π₀).act g *ᵥ chart e v = chart e (bandOp e π₀ g v) := row_action _ _ _

theorem motion_stable (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (b : κ) :
    (bandMotion e π₀).stable (bandSet π₀ b) := by
  intro g u w
  obtain ⟨v,rfl⟩ := chart_surj e u
  let x : axis e (bandSet π₀ b) := ⟨v,(chart_axis _ _ _).mp w⟩
  rw [motion_chart,chart_axis]
  change bandOp e π₀ g (x:E) ∈ _
  rw [band_op_on]
  exact (g b x).prop

theorem band_distance_up (g h : BandGroup e π₀) (s : Finset ι) (p : 0 ≤ a)
    (w : ∀ x : E, x ∈ axis e s → ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ a*‖x‖) :
    (bandMotion e π₀).distance s g h ≤ a := by
  apply RealBlocks.Motion.upper _ p
  intro u z
  obtain ⟨v,rfl⟩ := chart_surj e u
  rw [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart]
  exact w v ((chart_axis _ _ _).mp z)

theorem band_distance_low (g h : BandGroup e π₀) (s : Finset ι)
    (z : x ∈ axis e s) :
    ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ (bandMotion e π₀).distance s g h*‖x‖ := by
  have w := (bandMotion e π₀).attains g h ((chart_axis _ _ _).mpr z)
  rwa [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart] at w

end

/-! The matrix gauge equals the operator distance on the whole space and on each band. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

theorem motion_norm (g h : BandGroup e π₀) :
    (bandMotion e π₀).ambient.d g h = ‖bandOp e π₀ g - bandOp e π₀ h‖ := by
  apply le_antisymm
  · exact band_distance_up g h _ (norm_nonneg _) (fun x _ => (bandOp e π₀ g - bandOp e π₀ h).le_opNorm x)
  apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn univ _ _)
  intro x
  apply band_distance_low
  rw [← chart_axis]
  intro i w
  exact False.elim (w (mem_univ _))

theorem motion_restrict (g h : BandGroup e π₀) (b : κ) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).d g h = ‖op (g b)-op (h b)‖ := by
  apply le_antisymm
  · apply band_distance_up g h _ (norm_nonneg _)
    intro x hx
    let v : axis e (bandSet π₀ b) := ⟨x,hx⟩
    change ‖bandOp e π₀ g (v:E)-bandOp e π₀ h (v:E)‖ ≤ _
    rw [band_op_on,band_op_on]
    exact (op (g b)-op (h b)).le_opNorm v
  · apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn _ _ _)
    intro v
    have a := band_distance_low g h _ v.prop
    rw [band_op_on,band_op_on] at a
    exact a

theorem motion_square (g h : BandGroup e π₀) :
    (bandMotion e π₀).square g h = ‖vec (bandOp e π₀ g - bandOp e π₀ h)‖^2 := by
  rw [RealBlocks.Motion.by_cols,vec_norm e]
  apply sum_congr rfl
  intro i _
  have c : Pi.single i (1:ℝ) = chart e (e i) := by
    ext j
    simp only [Pi.single_apply,chart,orthonormal_iff_ite.mp e.orthonormal]
  rw [RealBlocks.Motion.colError,c,motion_chart,motion_chart,chart_sub,mag_chart,sub_apply]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
