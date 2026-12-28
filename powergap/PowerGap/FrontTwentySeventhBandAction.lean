/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSpectralCode

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Weighted masses of spectral bands and the loss from discarding large bands. -/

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

def bandIds (π₀ : ι → κ) := univ.image π₀

def bandSet (π₀ : ι → κ) (b : κ) := univ.filter (fun i => π₀ i = b)

def lightIds (π₀ : ι → κ) (m : ℕ) :=
  (bandIds π₀).filter fun b => (bandSet π₀ b).card ≤ m

def bandLoss [DecidableEq ι] (π₀ : ι → κ) (m : ℕ) :=
  univ.filter fun i => ∀ b ∈ lightIds π₀ m, i ∉ bandSet π₀ b

def bandMass (π₀ : ι → κ) (wt : ι → ℝ) (b : κ) :=
  ∑ i ∈ bandSet π₀ b, wt i

theorem band_mem (π₀ : ι → κ) (i : ι) : π₀ i ∈ bandIds π₀ :=
  mem_image_of_mem _ (mem_univ _)

theorem band_point (π₀ : ι → κ) (i : ι) (b : κ) :
    i ∈ bandSet π₀ b ↔ π₀ i = b := by simp [bandSet]

theorem band_id_bound (π₀ : ι → κ) (m : ℕ) : (lightIds π₀ m).card ≤ Fintype.card ι :=
  (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)

theorem band_mass_sum (π₀ : ι → κ) (wt : ι → ℝ) :
    ∑ b ∈ bandIds π₀, bandMass π₀ wt b = ∑ i, wt i :=
  sum_fiberwise_of_maps_to (fun i _ => band_mem π₀ i) _

theorem band_card_sum (π₀ : ι → κ) :
    ∑ b ∈ bandIds π₀, ((bandSet π₀ b).card:ℝ) = Fintype.card ι := by
  simpa only [bandMass,sum_const,nsmul_eq_mul,mul_one,card_univ] using
    band_mass_sum π₀ (fun _ => 1)

end

/-! Control the total dimension of the large bands using a weighted sum of squares. -/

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

variable [DecidableEq ι]

theorem band_loss_iff {i : ι} :
    i ∈ bandLoss π₀ m ↔ m < (bandSet π₀ (π₀ i)).card := by
  rw [bandLoss,Finset.mem_filter]
  simp only [mem_univ,true_and,lightIds,Finset.mem_filter,band_point]
  constructor
  · intro h
    exact lt_of_not_ge (fun w => h _ ⟨band_mem π₀ i,w⟩ rfl)
  · rintro h _ ⟨_,l⟩ rfl
    exact h.not_ge l

theorem band_loss_sum (π₀ : ι → κ) (m : ℕ) :
    ((bandLoss π₀ m).card:ℝ) =
      ∑ b ∈ bandIds π₀, if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0 := by
  have e := band_mass_sum π₀ (fun i => if i ∈ bandLoss π₀ m then 1 else 0)
  rw [← sum_filter,show univ.filter (fun i => i ∈ bandLoss π₀ m) = bandLoss π₀ m by ext;simp,
    sum_const,nsmul_eq_mul,mul_one] at e
  rw [← e]
  apply sum_congr rfl
  intro b _
  unfold bandMass
  rw [show (if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0) =
    ∑ _ ∈ bandSet π₀ b, if m < (bandSet π₀ b).card then (1:ℝ) else 0 by
      rw [sum_const,nsmul_eq_mul];split <;>simp]
  apply sum_congr rfl
  intro i h
  simp only [band_loss_iff,(band_point _ _ _).mp h]

theorem band_pay {u r : ℝ} (a : r ≤ u) :
    (m:ℝ)*(if (m:ℝ)<u then u else 0) ≤ 2*m*(u-r)+r^2 := by
  split
  · rename_i h
    nlinarith only [sq_nonneg (r-m),mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) m)]
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a)) (sq_nonneg _)

end

/-! Sum the dimension estimate and express it through the trace deficit. -/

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

theorem band_pay_total [DecidableEq ι] (π₀ : ι → κ) (m : ℕ) (a : ∀ i, wt i ≤ 1) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*((Fintype.card ι:ℝ)-∑ i, wt i) + ∑ b ∈ bandIds π₀, bandMass π₀ wt b^2 := by
  rw [band_loss_sum,← band_card_sum π₀,← band_mass_sum π₀,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  simpa only [Nat.cast_lt] using band_pay (m:=m) (show bandMass π₀ wt b ≤ ((bandSet π₀ b).card:ℝ) by
    unfold bandMass
    exact (sum_le_sum fun i _ => a i).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one]))

theorem band_pay_trace [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    (π₀ : ι → κ) (P : Submodule ℝ E) (m : ℕ) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*(dR E-realTr P.starProjection) +
        ∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b^2 := by
  have a := band_pay_total π₀ m (fun i => (cos_weight_unit e P i).2)
  rw [cos_weight_sum,← finrank_eq_card_basis e.toBasis] at a
  exact a

end

/-! Use positivity outside a single band to estimate the weighted sum of squares. -/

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

theorem band_square_cost (π₀ : ι → κ) (w : ∀ i, 0 ≤ wt i)
    (K : ι → ι → ℝ) (p : ∀ i j, 0 ≤ K i j)
    (h : ∀ i j, π₀ i = π₀ j → a ≤ K i j) :
    a*(∑ b ∈ bandIds π₀, bandMass π₀ wt b ^ 2) ≤
      ∑ i, ∑ j, wt i * wt j * K i j := by
  rw [mul_sum,← band_mass_sum π₀ (fun i => ∑ j, wt i * wt j * K i j)]
  apply sum_le_sum
  intro b _
  unfold bandMass
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (bandSet π₀ b)) (fun j _ _ => mul_nonneg (mul_nonneg (w i) (w j)) (p i j)))
  apply sum_le_sum
  intro j hj
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left
    (h i j (((band_point _ _ _).mp hi).trans ((band_point _ _ _).mp hj).symm))
    (mul_nonneg (w i) (w j))

end

/-! A projected power-trace test for the mass of large spectral bands. -/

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

theorem band_square_trace (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E)
    (pl : 0 < l)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)*(∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b ^ 2) ≤
      8*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 := by
  have a := (band_square_cost π₀ (fun i => (cos_weight_unit e P i).1)
    _ (fun i j => cos_kernel_pos h i j l)
    (fun i j z => cos_kernel_near h i j (within i j z))).trans (cos_energy h P l)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<l by exact_mod_cast pl)
  linarith only [a]

theorem band_trace_square (P : Submodule ℝ E) (X : Rot E)
    (p : 0 < dR E) (l : ℕ) :
    ∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 =
      dR E^2 * ∑ n ∈ range l, tau (P.starProjection * op (X^n))^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [tau_eq,← mul_pow,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

theorem band_loss_bound [DecidableEq ι] (h : Diagonal e (cosOp X) c₁)
    (p : 0 < dR E) (pl : 0 < l) (pm : 0 < m)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss π₀ m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have r := band_pay_trace e π₀ P m
  have s := band_square_trace h P pl within
  rw [band_trace_square P X p] at s
  have t : (0:ℝ) < (l:ℝ)*m := by positivity
  apply le_of_mul_le_mul_left _ t
  linarith only [s,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left high t.le,mul_le_mul_of_nonneg_left power p.le]

end

/-! Concrete spectral bands at inverse-cubic cosine resolution. -/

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

open scoped Classical

def angleBand (X : Rot E) : Fin (finrank ℝ E) → Set ℝ :=
  specCode (angleValues X) (8 * dR E^3)⁻¹

def bandSpace (X : Rot E) (b : Set ℝ) :=
  axis (angleBasis X) (bandSet (angleBand X) b)

theorem angle_band_near (p : 1 ≤ dR E) (l₀ : l ≤ finrank ℝ E)
    (i j : Fin (finrank ℝ E)) (e : angleBand X i = angleBand X j) :
    (l:ℝ)^2 * |angleValues X i-angleValues X j| ≤ 1/4 := by
  have a := spec_near (c₁:=angleValues X) (ρ:=(8*dR E^3)⁻¹) e (by positivity)
  rw [Fintype.card_fin] at a
  have h : (l:ℝ) ≤ dR E := by unfold dR;exact_mod_cast l₀
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) a
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  change dR E^2 * ((dR E+1)*(8*dR E^3)⁻¹) ≤ 1/4
  field_simp
  linarith only [p]

theorem angle_band_loss (p : 0 < l) (l₀ : l ≤ finrank ℝ E) (pm : 0 < m)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss (angleBand X) m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have d : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  exact band_loss_bound (angle_diag X) (zero_lt_one.trans_le d) p pm
    (angle_band_near d l₀) high power

theorem band_dimension (X : Rot E) (z : Set ℝ) (h : z ∈ lightIds (angleBand X) m) :
    finrank ℝ (bandSpace X z) ≤ m := by
  rw [bandSpace,axis_rank];exact (mem_filter.mp h).2

theorem band_separation (X : Rot E) (z : Set ℝ) :
    Separated (bandSet (angleBand X) z) (angleValues X) (8 * dR E^3)⁻¹ := by
  intro i h j w
  apply spec_apart
  intro e
  exact w ((band_point _ _ _).mpr (e.symm.trans ((band_point _ _ _).mp h)))

end

/-! Independently correct the action on each spectral band. -/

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

theorem band_correct (v : commError P.starProjection X ≤ δ) (sm : δ < 1) :
    ∃ U : Rot P, Shadows P.subtypeₗᵢ X U (2*δ) := by
  have p := (commError_nonneg _ _).trans v
  have e := compressed_action v
  have r (x : P) : (1-δ)*‖x‖ ≤ ‖Rotations.compress P (op X) x‖ := by
    have a := (norm_sub_norm_le _ _).trans (e x)
    rw [X.norm_map] at a
    change ‖x‖ - ‖Rotations.compress P (op X) x‖ ≤ δ*‖x‖ at a
    linarith only [a]
  obtain ⟨U,h⟩ := polar _ p sm ((compress_le P _).trans (norm_op X)) r
  refine ⟨U,fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (P.subtypeₗᵢ (Rotations.compress P (op X) x)),two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (e x) ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact ((op U-Rotations.compress P (op X)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem band_cos_comm (w : commError (op X) Y ≤ δ) :
    commError (cosOp X) Y ≤ δ := by
  have u := commError_add w ((commError_adjoint (op X) Y).le.trans w)
  rw [cosOp,← reverse_adj,commError_smul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [u]

theorem band_comm (p : 0 < dR E) (w : commError (op X) Y ≤ δ) (z : Set ℝ) :
    commError (bandSpace X z).starProjection Y ≤ 8*dR E^5*δ := by
  have a := (angle_diag X).cut (band_separation X z) (by positivity) (band_cos_comm w)
  rw [Fintype.card_fin,inv_inv] at a
  refine le_trans a ?_
  unfold dR
  exact le_of_eq (by ring)

end

/-! Orthogonal maps on individual bands and comparison with an ambient rotation. -/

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

variable [DecidableEq ι]

abbrev BandGroup (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :=
  ∀ b, Rot (axis e (bandSet π₀ b))

def Tracks (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (X : Rot E) (U : BandGroup e π₀) (δ : ℝ) :=
  ∀ b, Shadows (axis e (bandSet π₀ b)).subtypeₗᵢ X (U b) δ

variable {g₁ g₂ : BandGroup e π₀}

omit [FiniteDimensional ℝ E] [DecidableEq ι]

theorem Tracks.inv (w : Tracks e π₀ X g₁ δ) : Tracks e π₀ X⁻¹ g₁⁻¹ δ :=
  fun b => (w b).symm

theorem Tracks.mul (u : Tracks e π₀ X g₁ δ) (v : Tracks e π₀ Y g₂ ε) :
    Tracks e π₀ (X*Y) (g₁*g₂) (δ+ε) := by
  rw [add_comm];exact fun b => (u b).mul (v b)

theorem Tracks.increase (u : Tracks e π₀ X g₁ δ) (l : δ ≤ ε) : Tracks e π₀ X g₁ ε :=
  fun b v => (u b v).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))

theorem Tracks.id (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    Tracks e π₀ 1 1 0 := by
  intro b x
  change ‖(x:E)-(x:E)‖ ≤ _
  simp

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
