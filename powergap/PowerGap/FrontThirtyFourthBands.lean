/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFourthSpectralCode
public import PowerGap.FrontSieveBlockAscent
public import PowerGap.FrontThirtyFourthGridDepth

/-! FrontThirtyFourthBandAction -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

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

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthMotionNorm -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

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
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26602107) X)
    (y : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26602107) Y)
    (r : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26602107) Z)
    (h : ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) (Z⁻¹*Y) g (2*(tower t 26605440)⁻¹) := by
  have a := height_factor z.big (le_refl (heightN t 26602107)) (by decide)
    (by decide : 26602107 < 26602773) (by decide : 2 ≤ 80000)
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  rw [← conjugate_distance] at h
  obtain ⟨u,w⟩ := cell_small d h
  have c := m.turn_tiny z (v.weaken (by omega) (Subset.refl _))
    ((r.inv.mul y).weaken (by omega) (Subset.refl _)) u w
  have fee := dim_fee z.big z.dim (by decide : 3 < 26605440)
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

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthBandCap -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Lifting words and separated sets through an isometric representation. -/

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

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

omit [FiniteDimensional ℝ E]

theorem image_word [DecidableEq (Rot E)] (Φ : G →* Rot E) (h : 1 ∈ W₁)
    (s : ∀ g ∈ W₁, g⁻¹ ∈ W₁) (r : W₂ ⊆ W₁)
    (x : X ∈ (symmetric (W₂.image Φ))^p) : ∃ g ∈ W₁^p, Φ g = X := by
  induction p generalizing X with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(map_one Φ).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x ⊢
    obtain ⟨Y,a,Z,b,rfl⟩ := mem_mul.mp x
    obtain ⟨g,u,rfl⟩ := ih a
    have w : ∃ k ∈ W₁, Φ k = Z := by
      rcases mem_insert.mp b with rfl|l
      · exact ⟨1,h,map_one _⟩
      rcases mem_union.mp l with l|l
      · obtain ⟨k,q,rfl⟩ := mem_image.mp l
        exact ⟨k,r q,rfl⟩
      obtain ⟨V,k,rfl⟩ := Finset.mem_inv.mp l
      obtain ⟨j,e,rfl⟩ := mem_image.mp k
      exact ⟨j⁻¹,s _ (r e),map_inv _ _⟩
    obtain ⟨k,t,rfl⟩ := w
    exact ⟨g*k,mul_mem_mul u t,map_mul _ _ _⟩

omit [DecidableEq G] in
theorem image_apart [DecidableEq (Rot E)]
    (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (p : 0 ≤ δ) (w : Phases.Apart D₀ δ W₂) :
    (W₂.image Φ).card = W₂.card ∧ UDSeparated (W₂.image Φ) δ := by
  constructor
  · apply card_image_of_injOn
    intro g a h b z
    by_contra ne
    have r := w g a h b ne
    rw [e,z,sub_self,norm_zero] at r
    exact p.not_gt r
  intro X x Y y ne
  obtain ⟨g,a,rfl⟩ := mem_image.mp x
  obtain ⟨h,b,rfl⟩ := mem_image.mp y
  exact (w g a h b (fun c => ne (congrArg Φ c))).trans_eq (e g h)

end

/-! Obtain the one-band packing step from a bound on covered products. -/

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

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

theorem image_step {H q' : ℕ} (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (g : CoveredProducts p n (2^H) q') (d : finrank ℝ E ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    D₀.Step p δ H q' := by
  classical
  intro S h s net W sub sep
  obtain ⟨T,_,size,cov⟩ := net
  obtain ⟨card,ap⟩ := image_apart e (by norm_num) sep
  rw [← card]
  apply le_of_lt
  refine g _ (T.image (fun x => op (Φ x))) d (card_image_le.trans size) ap ?_
  intro X x
  obtain ⟨u,a,rfl⟩ := image_word Φ h s sub x
  obtain ⟨y,b,l⟩ := cov u a
  exact ⟨op (Φ y),mem_image_of_mem _ b, (e u y).symm.le.trans (l.trans v)⟩

theorem one_band_step [DecidableEq ι] [DecidableEq (BandGroup e π₀)]
    (b : κ) (g : CoveredProducts p n (2^H) q) (d : (bandSet π₀ b).card ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).Step p δ H q := by
  let F : BandGroup e π₀ →* Rot (axis e (bandSet π₀ b)) :=
    { toFun := fun h => h b, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact image_step (Φ:=F) (fun x y => motion_restrict x y b) g
    ((axis_rank _ _).le.trans d) v

end

/-! Numerical input to the finite counting theorem on an orthogonal direct sum. -/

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

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

structure BandPlan (d n : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  η : ℝ
  t : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  e : ℕ
  J : ℕ
  h : ℕ
  z : ℕ
  N : ℕ
  p : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  H : ℕ → ℕ
  K : ℕ → ℕ
  q : ℕ → ℕ
  hc : 0 < c
  ha : 0 ≤ a
  hb : 0 ≤ b
  small : 2*(b+2*a) < c^2
  many : 2 < (t:ℝ)*c^2
  budget : (d:ℝ) ≤ k*a
  jk : 0 < j
  scale : (k:ℝ) ≤ (j:ℝ)^2*c
  dyadic : l = 2^e
  dim : (d:ℝ)^2 ≤ 2^l
  enough : 128*(l:ℝ)^2 ≤ J*b^2
  eta : 0 ≤ η
  pos : 0 < J
  blocks : d ≤ 2^h
  fit : t*(1+4*(h+z)) ≤ N
  precision : (4^N*(2*η))^2 ≤ b/2
  depth : (2*Phases.pulse z)^2 ≤ c
  hp : 0 < p
  hw : 0 < w
  grid : (d:ℝ) ≤ (w:ℝ)^2 * (27*c)
  last : 2^(v*4)*(8*w+1)^(d^2) < 2^(q u)
  cost : ∀ i < u, 2*(2^(v*4)*(8*(k+1)*j+1)^k) < 2^(H i)
  price : ∀ i < u, K i ≤ H i
  saving : ∀ i < u, (2*J)^(2*t)*H i ≤ q i
  fine : η ≤ ((p:ℝ)^100)⁻¹
  step : ∀ i < u, CoveredProducts p n (2^(K i)) (q (i+1))

def BandPlan.span {d n : ℕ} (B : BandPlan d n) := (4^B.N*B.p)^B.u

theorem BandPlan.miss {d n r : ℕ} (B : BandPlan d n) (h : (r:ℝ) ≤ B.c*d) :
    (2*Phases.pulse B.z)^2*d + 4*r ≤ (27*B.c)*d := by
  linarith only [h,mul_le_mul_of_nonneg_right B.depth (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) r]

end

/-! Apply finite backward counting to the action on all the light bands. -/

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

open Growth.Sieve.Phases
variable {s₁ s₂ : Finset (BandGroup e π₀)} {d : ℕ}

theorem BandPlan.ascend [DecidableEq (BandGroup e π₀)] [Nonempty ι]
    (plan : BandPlan d n) (dim : Fintype.card ι = d)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*d)
    (one : 1 ∈ s₁) (sym : ∀ x ∈ s₁, x⁻¹ ∈ s₁)
    (loc : ∀ U ⊆ s₁^plan.span,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) →
      (∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤ (27*plan.c)*d) →
      U.card ≤ 2^(plan.v*4))
    (sub : s₂ ⊆ s₁)
    (sep : ∀ x ∈ s₂, ∀ y ∈ s₂, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) :
    s₂.card < 2^(plan.q 0) := by
  subst d
  let F := bandMotion e π₀
  refine F.from_blocks (Q:=bandSet π₀) (r:=lightIds π₀ n)
    (q:=plan.q) (K:=plan.K) (H:=plan.H)
    one sym (motion_stable e π₀) plan.hc plan.ha plan.hb plan.small plan.many
    plan.budget plan.jk plan.scale plan.dyadic plan.dim plan.enough plan.eta plan.pos
    ((band_id_bound _ _).trans plan.blocks) plan.fit plan.precision
    (plan.miss miss) ?_ plan.hp plan.hw plan.grid plan.last plan.cost plan.price
    plan.saving ?_ sub ?_
  · intro U hu ap sm
    apply loc U hu
    · intro x hx y hy ne
      rw [← motion_norm];exact ap x hx y hy ne
    · intro x hx y hy
      rw [← motion_square];exact sm x hx y hy
  · intro i hi b hb
    exact one_band_step b (plan.step i hi) (mem_filter.mp hb).2 plan.fine
  · intro x hx y hy ne
    rw [motion_norm];exact sep _ hx _ hy ne

end

/-! Comparing corrected matrices in operator and Hilbert--Schmidt distance. -/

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

theorem Tracks.norm (u : Tracks e π₀ X g₁ δ) (p : 0 ≤ δ) :
    ‖op X-bandOp e π₀ g₁‖ ≤ dR E^2 * δ := by
  unfold dR
  rw [finrank_eq_card_basis e.toBasis]
  apply entry_bound e _ p
  intro i j
  have z : ‖⟪e i,(op X-bandOp e π₀ g₁) (e j)⟫‖ ≤ ‖e i‖*‖(op X-bandOp e π₀ g₁) (e j)‖ :=
    norm_inner_le_norm _ _
  rw [Real.norm_eq_abs,e.orthonormal.norm_eq_one,one_mul] at z
  refine z.trans ?_
  let v : axis e (bandSet π₀ (π₀ j)) := ⟨e j,band_axis e π₀ j⟩
  change ‖op X (e j)-bandOp e π₀ g₁ (v:E)‖ ≤ _
  rw [band_op_on]
  have a := u (π₀ j) v
  exact a.trans_eq (by change δ*‖e j‖ = _;rw [e.orthonormal.norm_eq_one,mul_one])

omit [FiniteDimensional ℝ E] in
theorem matrix_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖M-N‖ ≤ ‖N₁-N₂‖+2*δ := by
  have a := (norm_sub_le_norm_sub_add_norm_sub M N₁ N).trans
    (add_le_add h (norm_sub_le_norm_sub_add_norm_sub N₁ N₂ N))
  rw [norm_sub_rev N₂ N] at a
  linarith only [a,w]

theorem hs_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖vec (M-N)‖^2 ≤ 2*‖vec (N₁-N₂)‖^2 + 8*dR E*δ^2 := by
  have e : M-N = (N₁-N₂) + ((M-N₁)-(N-N₂)) := by abel
  have a := (norm_sub_le (M-N₁) (N-N₂)).trans (add_le_add h w)
  rw [e,vec_add]
  refine (norm_pair_sq _ _).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left ((vec_bound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold dR
  exact le_of_eq (by ring)

end

/-! Lifting a whole product to a product of the original normal words. -/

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

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

def HasLifts (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (s : Finset (BandGroup e π₀)) (A T : Finset (Rot E)) (n : ℕ) (δ : ℝ) :=
  ∀ g ∈ s, ∃ X, AtMost A T n X ∧ Tracks e π₀ X g δ

omit [FiniteDimensional ℝ E]

theorem HasLifts.pow (h : HasLifts e π₀ s₁ A₁ T n δ) (l : ℕ) :
    HasLifts e π₀ (s₁^l) A₁ T (l*n) ((l:ℝ)*δ) := by
  induction l with
  | zero =>
    intro g x
    simp only [pow_zero,Finset.mem_one] at x
    subst g
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨1,AtMost.one _ _ _,Tracks.id _ _⟩
  | succ l ih =>
    intro g x
    rw [pow_succ] at x
    obtain ⟨f,a,g,b,rfl⟩ := mem_mul.mp x
    obtain ⟨X,i,j⟩ := ih _ a
    obtain ⟨Y,v,w⟩ := h _ b
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨X*Y,i.mul v,j.mul w⟩

def withReverse {G : Type} [Group G] [DecidableEq G] (s : Finset G) :=
  insert 1 (s ∪ s⁻¹)

theorem HasLifts.sym (h : HasLifts e π₀ s₁ A₁ T n δ) (p : 0 ≤ δ) :
    HasLifts e π₀ (withReverse s₁) A₁ T n δ := by
  intro g x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,AtMost.one _ _ _,(Tracks.id _ _).increase p⟩
  rcases mem_union.mp x with x|x
  · exact h _ x
  obtain ⟨f,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨X,u,w⟩ := h _ y
  exact ⟨X⁻¹,u.inv,w.inv⟩

end

/-! Uniform allowances for the local transfer through the full product length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def BandPlan.FitsCell (P : BandPlan d n) (t : ℕ) :=
  P.span ≤ heightN t 26601440 ∧ P.c ≤ 1/10^24 ∧
  P.η ≤ 1/10^12 ∧ 8*(tower t 26602773)⁻¹ ≤ P.η ∧ 10+P.η/2 ≤ 2^P.v*(P.η/2)

theorem BandPlan.span_pos (P : BandPlan d n) : 1 ≤ P.span := by
  have := P.hp
  exact pow_pos (mul_pos (by positivity) this) _

theorem cell_total_length (big : 120000000 ≤ t)
    (l : k ≤ heightN t 26601440) :
    k * (heightN t 26601440+heightN t 26601440) ≤ heightN t 26602107 := by
  have a := height_factor big (le_refl (heightN t 26601440)) (by decide)
    (by decide : 26601440 < 26601773) (by decide : 2 ≤ 80000)
  rw [← two_mul]
  refine (Nat.mul_le_mul (l.trans (height_le big (by decide : 26601440 ≤ 26601773))) a).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem cell_correction (big : 120000000 ≤ t) (dim : d ≤ t^74350000)
    (l : k ≤ heightN t 26601440) :
    (d:ℝ)^2 * ((k:ℝ)*(2*(tower t 26605440)⁻¹)) ≤ (tower t 26602773)⁻¹ := by
  have a := inv_count big l (by decide) (by decide : 26601440 < 26604107)
    (by decide : 26604107 < 26605440) (by norm_num : (2:ℝ) ≤ 80000)
  rw [mul_comm 2 (k:ℝ),mul_assoc] at a
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg (d:ℝ))).trans ?_
  refine inv_fee big (by decide) ?_
  simpa only [one_mul] using dim_fee big dim (by decide : 3 < 26602773)
    (by norm_num : (1:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)

end

/-! The local bound for families of corrected actions over every required length. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem BandPlan.FitsCell.diameter (fit : plan.FitsCell t) (x : ℝ)
    (h : x ≤ 27*plan.c*(finrank ℝ E:ℝ)) :
    2*x+8*dR E*((tower t 26602773)⁻¹)^2 ≤ dR E/10^20 := by
  obtain ⟨_,a,b,l,_⟩ := fit
  have q := (inv_pos.mpr (tower_pos t 26602773)).le
  have u := pow_le_pow_left₀ q
    (show (tower t 26602773)⁻¹ ≤ 1/10^12 by linarith only [b,l]) 2
  change x ≤ 27*plan.c*dR E at h
  linarith only [h,mul_le_mul_of_nonneg_right a (dR_nonneg E),
    mul_le_mul_of_nonneg_left u (dR_nonneg E),dR_nonneg E]

theorem FieldDesign.band_cap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (w : HasLifts e π₀ s₁ ((relatives s B)^windowN t 26604773 η)
      T (heightN t 26601440+heightN t 26601440) (2*(tower t 26605440)⁻¹))
    (U : Finset (BandGroup e π₀)) (sub : U ⊆ s₁^plan.span)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤
      (27*plan.c)*(finrank ℝ E:ℝ)) :
    U.card ≤ 2^(plan.v*4) := by
  have a := cell_correction z.big z.dim fit.1
  have l := cell_total_length z.big fit.1
  have g := w.pow plan.span
  have aux (x) (hx : x ∈ U) : ∃ Y, AtMost ((relatives s B)^windowN t 26604773 η)
      T (heightN t 26602107) Y ∧ ‖op Y-bandOp e π₀ x‖ ≤ (tower t 26602773)⁻¹ := by
    obtain ⟨Y,y,b⟩ := g x (sub hx)
    exact ⟨Y,y.weaken l (Subset.refl _), (b.norm (by
      have := tower_pos t 26605440;positivity)).trans a⟩
  choose! R c r using aux
  have h := fit.2.2.2.1
  refine m.local_count z U R c ?_ ?_ (by linarith only [h] :
    4*(tower t 26602773)⁻¹ ≤ plan.η/2) fit.2.2.2.2
  · intro x hx y hy
    exact (hs_compare (r x hx) (r y hy)).trans (fit.diameter _ (small _ hx _ hy))
  · intro x hx y hy ne
    have a := matrix_compare (M:=bandOp e π₀ x) (N:=bandOp e π₀ y)
      (N₁:=op (R x)) (N₂:=op (R y))
      ((norm_sub_rev _ _).le.trans (r x hx)) ((norm_sub_rev _ _).le.trans (r y hy))
    linarith only [a,h,sep _ hx _ hy ne,plan.eta]

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthCellPower -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Preserve separated labels in the corrected representation. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem reverse_in {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    S ⊆ withReverse S ∧ 1 ∈ withReverse S ∧ ∀ x ∈ withReverse S, x⁻¹ ∈ withReverse S := by
  refine ⟨fun _ a => mem_insert_of_mem (mem_union_left _ a),mem_insert_self _ _,?_⟩
  intro x h
  rcases mem_insert.mp h with rfl|h
  · rw [inv_one];exact mem_insert_self _ _
  apply mem_insert_of_mem
  rcases mem_union.mp h with j|j
  · exact mem_union_right _ (Finset.mem_inv.mpr ⟨x,j,rfl⟩)
  obtain ⟨y,v,rfl⟩ := Finset.mem_inv.mp j
  rw [inv_inv];exact mem_union_left _ v

omit [DecidableEq (Rot E)] [DecidableEq (BandGroup e π₀)] in
theorem corrected_separation (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74350000)
    (fit : plan.FitsCell t)
    (h : Tracks e π₀ X g₁ (2*(tower t 26605440)⁻¹))
    (l : Tracks e π₀ Y g₂ (2*(tower t 26605440)⁻¹))
    (s : 2*plan.η < ‖op X-op Y‖) :
    plan.η < ‖bandOp e π₀ g₁-bandOp e π₀ g₂‖ := by
  have a := cell_correction big dim (height_pos t 26601440)
  rw [Nat.cast_one,one_mul] at a
  have p : 0 ≤ 2*(tower t 26605440)⁻¹ := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (tower_pos _ _).le)
  have b := matrix_compare ((h.norm p).trans a) ((l.norm p).trans a)
  linarith only [s,b,fit.2.2.2.1,plan.eta]

end

/-! Count an indexed family by its corrected actions. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.band_packing [DecidableEq ι] {Ω : Type}
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ))
    (U : Finset Ω) (W : Ω → Rot E) (g : Ω → BandGroup e π₀)
    (w : ∀ i ∈ U, AtMost ((relatives s B)^windowN t 26604773 η)
      T (heightN t 26601440+heightN t 26601440) (W i))
    (tr : ∀ i ∈ U, Tracks e π₀ (W i) (g i) (2*(tower t 26605440)⁻¹))
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2*plan.η < ‖op (W i)-op (W j)‖) :
    U.card < 2^(plan.q 0) := by
  have dim := (finrank_eq_card_basis e.toBasis).symm
  have : Nonempty ι := Fintype.card_pos_iff.mp
    ((Nat.zero_le _).trans_lt (z.high.trans_eq dim.symm))
  have a (i) (x : i ∈ U) (j) (y : j ∈ U) (h : i ≠ j) :=
    corrected_separation z.big z.dim fit (tr i x) (tr j y) (sep _ x _ y h)
  have inj : Set.InjOn g (U:Set Ω) := by
    intro i x j y r
    by_contra ne
    have b := a i x j y ne
    rw [r,sub_self,norm_zero] at b
    exact plan.eta.not_gt b
  have v : HasLifts e π₀ (U.image g) ((relatives s B)^windowN t 26604773 η)
      T (heightN t 26601440+heightN t 26601440) (2*(tower t 26605440)⁻¹) := by
    intro h t
    obtain ⟨i,x,rfl⟩ := mem_image.mp t
    exact ⟨W i,w i x,tr _ x⟩
  obtain ⟨sub,one,rev⟩ := reverse_in (U.image g)
  rw [← card_image_of_injOn inj]
  refine plan.ascend dim miss one rev (m.band_cap z fit (v.sym ?_)) sub ?_
  · have := tower_pos t 26605440;positivity
  intro x hx y hy ne
  obtain ⟨i,p,rfl⟩ := mem_image.mp hx
  obtain ⟨j,q,rfl⟩ := mem_image.mp hy
  exact a i p j q (fun h => ne (congrArg g h))

end

/-! A finite bound for a cell of conjugators, conditional on the lower-dimensional packing scales. -/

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
variable {plan : BandPlan (finrank ℝ E) n}

def FitsBands (X : Rot E) (plan : BandPlan (finrank ℝ E) n) :=
  ((bandLoss (angleBand X) n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ)

theorem FieldDesign.cell_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26601440) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26604773 η) T
      (heightN t 26601440) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (h : ∀ Z ∈ A₁, ∀ Y ∈ A₁, ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    A₁.card < 2^(plan.q 0) := by
  by_cases ne : A₁.Nonempty
  · obtain ⟨Z,r⟩ := ne
    have a := height_le z.big (by decide : 26601440 ≤ 26602107)
    have g (Y : Rot E) (y : Y ∈ A₁) :=
      m.cell_action z (v.weaken a (Subset.refl _)) ((w _ y).weaken a (Subset.refl _))
      ((w _ r).weaken a (Subset.refl _)) (h _ r _ y)
    choose! G k using g
    refine m.band_packing z fit bands A₁ (fun Y => Z⁻¹*Y) G
      (fun _ y => (w _ r).inv.mul (w _ y)) k ?_
    intro U u V q l
    rw [shift_distance]
    exact sep _ u _ q l
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  positivity

end

/-! Maximal separated conjugates and the resulting loss in cardinality. -/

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
variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.cell_net (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26601440) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26604773 η) T
      (heightN t 26601440) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (p : 0 ≤ ρ) (sm : 2*ρ ≤ cellRadius E) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), UDSeparated C ρ ∧
      A₁.card ≤ C.card*2^(plan.q 0) := by
  let f (Y : Rot E) := Y*X*Y⁻¹
  obtain ⟨C,u,a,e⟩ := ud.net (A₁.image f) p
  refine ⟨C,u,a,?_⟩
  let V (Z : Rot E) := A₁.filter fun Y => ‖op (f Y)-op Z‖ ≤ ρ
  have h (Z) : V Z ⊆ A₁ := filter_subset _ _
  have g (Z : Rot E) : (V Z).card ≤ 2^(plan.q 0) := by
    apply le_of_lt
    refine m.cell_count z fit bands v (fun _ j => w _ (h Z j))
      (fun _ j _ i => sep _ (h Z j) _ (h Z i)) ?_
    intro R r S s
    refine (norm_sub_le_norm_sub_add_norm_sub (op (f R)) (op Z) (op (f S))).trans ?_
    rw [norm_sub_rev (op Z)]
    exact (add_le_add (mem_filter.mp r).2 (mem_filter.mp s).2).trans
      ((two_mul ρ).symm.le.trans sm)
  have sub : A₁ ⊆ C.biUnion V := by
    intro Y y
    obtain ⟨Z,l,t⟩ := e _ (mem_image_of_mem f y)
    exact mem_biUnion.mpr ⟨Z,l,mem_filter.mpr ⟨y,t⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun Z _ => g Z).trans_eq (by rw [sum_const,smul_eq_mul])))

end

/-! A packing of conjugates in normalized distance from a projected trace-of-powers test. -/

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
variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] in
theorem bands_from_powers (pl : 0 < l) (l₀ : l ≤ finrank ℝ E) (pn : 0 < n)
    (high : dR E-realTr P.starProjection ≤ plan.c/4*dR E)
    (power : dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤
      plan.c/16*l*n) : FitsBands X plan := by
  refine (angle_band_loss pl l₀ pn high power).trans_eq ?_
  change _ = plan.c*dR E
  ring

theorem FieldDesign.many_conjugates (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t) (fine : plan.η ≤ cellRadius E)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26601440) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26604773 η) T
      (heightN t 26601440) Y)
    (sep : UDSeparated A₁ (2*plan.η)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(plan.q 0+plan.v*4) := by
  obtain ⟨D,u,g,a⟩ := m.cell_net z fit bands v w sep (half_pos (lt_of_lt_of_le
    (mul_pos (by norm_num) (inv_pos.mpr (tower_pos t 26602773))) fit.2.2.2.1)).le
      (by linarith only [fine] : 2*(plan.η/2) ≤ cellRadius E)
  have j := height_factor z.big (le_refl (heightN t 26601440)) (by decide)
    (by decide : 26601440 < 26602107) (by decide : 3 ≤ 80000)
  have k (Z) (z : Z ∈ D) : AtMost ((relatives s B)^windowN t 26604773 η)
      T (heightN t 26602107) Z := by
    obtain ⟨Y,h,rfl⟩ := mem_image.mp (u z)
    exact (((w _ h).mul v).mul (w _ h).inv).weaken (by omega) (Subset.refl _)
  obtain ⟨C,h,ap,r⟩ := m.code_extract z k g (by linarith only [fit.2.2.2.1]) fit.2.2.2.2
  refine ⟨C,h.trans u,ap,a.trans ((Nat.mul_le_mul_right _ r).trans_eq ?_)⟩
  rw [pow_add,mul_assoc,mul_comm (2^(plan.v*4))]

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthGridSavings -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! An entry grid shared by the terminal volume bound and each smaller test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def gridCount (d : ℕ) := 10^52*d

theorem ProbeSpace.large (s : ProbeSpace t) : 10^160 ≤ t :=
  s.1.trans (Nat.log_le_self _ _)

theorem grid_count_le (s : ProbeSpace t) (d : ℕ) : gridCount d ≤ t*d :=
  Nat.mul_le_mul_right _ (le_trans (by decide) s.large)

theorem grid_bound (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^74350000) :
    8*(gridCount d+1)*gridCount d+1 ≤ 2^(t^2) := by
  have kp : 0 < gridCount d := by unfold gridCount; positivity
  have k := (grid_count_le s d).trans (Nat.mul_le_mul_left _ dim)
  rw [← pow_succ'] at k
  have a : 8*(gridCount d+1)*gridCount d+1 ≤ 17*gridCount d^2 := by
    nlinarith only [kp]
  refine a.trans ((Nat.mul_le_mul (by omega : 17 ≤ t) (Nat.pow_le_pow_left k 2)).trans ?_)
  rw [← pow_mul,← pow_succ']
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((by decide : (74350000+1)*2+1 ≤ 10^160).trans s.large))

theorem grid_last_base (d : ℕ) : 8*gridCount d+1 ≤ 8*(gridCount d+1)*gridCount d+1 := by
  nlinarith only [Nat.zero_le ((gridCount d)^2)]

end

/-! Covering the local cap and the entry grid without consuming the price margin. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_overhead (big : 120000000 ≤ t) (floor : 53000000 ≤ A)
    (inc : d*t^4 ≤ t^A) (k₀ : k ≤ t*d) :
    t^26594773*4+t^2*k+1 < t^A := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 26594773+1 ≤ A)
  rw [pow_succ] at a
  have b := (Nat.mul_le_mul_right (t^26594773) (by omega : 16 ≤ t)).trans
    ((mul_comm _ _).le.trans a)
  have c : 2*(t^2*k) ≤ t^A := by
    refine le_trans ?_ inc
    have l := Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul_left (t^2) k₀)
    exact l.trans_eq (by ring)
  have p : 0 < t^26594773 := by positivity
  omega

theorem grid_cost (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^74350000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    2*(2^(t^26594773*4)*(8*(gridCount d+1)*gridCount d+1)^gridCount d) < 2^(t^A) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (grid_bound big s dp dim) _)))
  rw [← pow_mul,← pow_add,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (grid_overhead big floor inc (grid_count_le s d))

end

/-! The terminal bound for the sequence of product covers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_last (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^74350000) (A : ℕ) :
    2^(t^26594773*4)*(8*gridCount d+1)^(d^2) < 2^(t^(A+4*t+2)) := by
  have tp : 0 < t := by omega
  have h := (grid_last_base d).trans (grid_bound big s dp dim)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have v : d^2*t^4 ≤ t^(A+4*t+2) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  exact lt_trans (Nat.lt_succ_self _) (grid_overhead big (by omega) v
    (Nat.le_mul_of_pos_left _ tp))

end

/-! All backward steps fit in the adjusted product window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_shrink (big : 120000000 ≤ t) :
    4^t ≤ heightN t 26591440 := by
  have a : 4 ≤ heightN t 4 := height_const big (by decide) (by decide)
  exact (Nat.pow_le_pow_left a t).trans (height_raise big (by decide) le_rfl)

theorem grid_span (big : 120000000 ≤ t) :
    (4^t*heightN t 26591440)^t ≤ heightN t 26601440 := by
  have a := Nat.mul_le_mul_right (heightN t 26591440) (grid_shrink big)
  rw [← sq] at a
  have b := a.trans (height_raise big (by decide : 26591440 < 26598107) (by omega))
  exact (Nat.pow_le_pow_left b t).trans (height_raise big (by decide) le_rfl)

def gridTheta (t : ℕ) : ℝ := (tower t 26593107)⁻¹

theorem grid_fine (big : 120000000 ≤ t) :
    gridTheta t ≤ ((heightN t 26591440:ℝ)^100)⁻¹ := by
  rw [height_cast]
  exact inv_anti₀ (pow_pos (tower_pos _ _) _) (tower_raise (by omega) (by decide) (by omega))

theorem grid_macro (big : 120000000 ≤ t) (s : ProbeSpace t) (lo : 3 ≤ j) :
    (tower t j)⁻¹ ≤ 1/10^160 := by
  have p : 0 < t := by omega
  have a : t ≤ heightN t j :=
    height_poly big (by rw [pow_one] : t ≤ t^1) (one_le_pow₀ p) lo
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  rw [← height_cast]
  exact_mod_cast s.large.trans a

end

/-! Resolution checks for block correction and the local four-dimensional count. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_precision (big : 120000000 ≤ t) (s : ProbeSpace t) :
    ((4:ℝ)^t*(2*gridTheta t))^2 ≤ 1/10^52/2 := by
  have h : (4:ℝ)^t ≤ tower t 26591440 := by
    rw [← height_cast]
    exact_mod_cast grid_shrink big
  have a := inv_fee big (by decide : 26591440 < 26593107) h
  have b := grid_macro big s (by decide : 3 ≤ 26591440)
  unfold gridTheta
  rw [mul_left_comm]
  refine (pow_le_pow_left₀ (by have := tower_pos t 26593107; positivity)
    (mul_le_mul_of_nonneg_left (a.trans b) (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
  norm_num

theorem grid_fit (big : 120000000 ≤ t) (s : ProbeSpace t) :
    gridTheta t ≤ 1/10^12 ∧ 8*(tower t 26602773)⁻¹ ≤ gridTheta t ∧
      10+gridTheta t/2 ≤ 2^(t^26594773)*(gridTheta t/2) := by
  have z := grid_macro big s (by decide : 3 ≤ 26593107)
  refine ⟨z.trans (by norm_num),inv_const big (by decide) (by decide) (by norm_num),?_⟩
  have b := inv_const big (by decide : 26593107 < 26594773) (by decide)
    (by norm_num : (21:ℝ) ≤ 80000)
  have p : 21 ≤ tower t 26594773 * gridTheta t := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),mul_comm] at b
    exact b
  change 10+(tower t 26593107)⁻¹/2 ≤ tower t 26594773*((tower t 26593107)⁻¹/2)
  unfold gridTheta at p
  linarith only [p,z]

end

/-! Resolution relative to the inverse polynomial commutator test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_radius (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^74350000) :
    gridTheta t ≤ ((10:ℝ)^11*(d:ℝ)^5)⁻¹ := by
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  apply inv_anti₀ (by positivity)
  have c : (10:ℝ)^11 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 10^11 ≤ t)
  have y : (t:ℝ) ≤ tower t 4 := by
    rw [← height_cast]
    exact_mod_cast height_poly big (by rw [pow_one] : t ≤ t^1)
      (one_le_pow₀ (by omega : 1 ≤ t)) (by decide : 3 ≤ 4)
  have u : (d:ℝ)^5 ≤ tower t 4 := by
    simpa only [one_mul] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 5+1 ≤ t)
  refine (mul_le_mul (c.trans y) u (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) (by decide) (by omega)

end

/-! Integer margins in the sampling cost and the final four-coordinate charge. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_numbers (dp : 0 < d) :
    0 < gridCount d ∧ (d:ℝ) ≤ gridCount d * (1/10^52:ℝ) ∧
      (gridCount d:ℝ) ≤ (gridCount d:ℝ)^2*(1/10^24:ℝ) ∧
      (d:ℝ) ≤ (gridCount d:ℝ)^2*(27*(1/10^24:ℝ)) := by
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ p (by decide)
  unfold gridCount
  push_cast
  exact ⟨by positivity,by linarith only [],by linarith only [k,p],by linarith only [k,p]⟩

theorem grid_savings (big : 120000000 ≤ t) (e : ℕ)
    (h : (2*probeBits (2^e))^(2*10^49) ≤ t) (A i : ℕ) :
    (2*probeBits (2^e))^(2*10^49)*t^(A+4*i) ≤ t^(A+4*i+2) := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem grid_bits (big : 120000000 ≤ t) (floor : 53000000 ≤ A) :
    t^(A+4*0+2)+t^26594773*4 ≤ t^(A+3) := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 26594773 ≤ A+2)
  have h := Nat.mul_le_mul_left (t^(A+2)) (by omega : 5 ≤ t)
  rw [← pow_succ,show A+2+1=A+3 from rfl] at h
  rw [mul_zero,add_zero]
  omega

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthGridEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! A fully specified block plan with no residual asymptotic assumptions beyond a scale cutoff. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem GridCovers.ready (grid : GridCovers t n A)
    (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^74350000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    ∃ plan : BandPlan d n, plan.FitsCell t ∧ plan.η = gridTheta t ∧
      plan.c = 1/10^24 ∧ plan.q 0+plan.v*4 ≤ t^(A+3) := by
  obtain ⟨e,l,c⟩ := probe_degree s dim
  obtain ⟨k,b,a,g⟩ := grid_numbers dp
  have h : d ≤ 2^(2^e) := (Nat.le_self_pow (by decide) _).trans l
  have p : 0 ≤ gridTheta t := (inv_pos.mpr (tower_pos _ _)).le
  have j : 0 < probeBits (2^e) := by unfold probeBits; positivity
  have tp : 0 < t := by omega
  let plan : BandPlan d n :=
    { a := 1/10^52, b := 1/10^52, c := 1/10^24, η := gridTheta t
      t := 10^49, k := gridCount d, j := gridCount d, l := 2^e, e := e,
      J := probeBits (2^e), h := 2^e, z := 6, N := t, p := heightN t 26591440,
      u := t, w := gridCount d, v := t^26594773
      H := fun i => t^(A+4*i), K := fun i => t^(A+4*i), q := fun i => t^(A+4*i+2)
      hc := by norm_num
      ha := by norm_num
      hb := by norm_num
      small := by norm_num
      many := by norm_num
      budget := b, jk := k, scale := a, dyadic := rfl
      dim := by exact_mod_cast l
      enough := probe_enough _, eta := p, pos := j, blocks := h
      fit := probe_depth e c, precision := grid_precision big s
      depth := probe_pulse, hp := height_pos _ _, hw := k, grid := g
      last := grid_last big s dp dim A
      cost := fun i _ => grid_cost big s dp dim (by omega : 53000000 ≤ A+4*i)
        (inc.trans (Nat.pow_le_pow_right tp (by omega)))
      price := fun _ _ => le_rfl
      saving := fun i _ => grid_savings big e c A i
      fine := grid_fine big
      step := fun i _ => grid i }
  exact ⟨plan,⟨grid_span big,le_rfl,grid_fit big s⟩,rfl,rfl,grid_bits big floor⟩

end

/-! The projected trace implication with the packing and word budgets discharged. -/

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
variable {x₀ A e r₀ : ℕ}

def PowersOn (X : Rot E) (P : Submodule ℝ E) (n l : ℕ) : Prop :=
  0 < l ∧ l ≤ finrank ℝ E ∧ 0 < n ∧
  dR E-realTr P.starProjection ≤ 1/10^24/4*dR E ∧
  dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤ 1/10^24/16*l*n

theorem FieldDesign.grid_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (grid : GridCovers t n A) (floor : 53000000 ≤ A) (inc : finrank ℝ E*t^4 ≤ t^A)
    (pow : PowersOn X P n l)
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26601440) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26604773 η) T
      (heightN t 26601440) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(t^(A+3)) := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  obtain ⟨pl,le,pn,hi,wt⟩ := pow
  have b : FitsBands X plan :=
    bands_from_powers pl le pn (by rw [c]; exact hi) (by rw [c]; exact wt)
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))⟩

end

/-! The cost at the actual dimension, with no assumption that the dimension is a power. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure BandBill (t d k b : ℕ) : Prop where
  available : ∃ n A : ℕ, 0 < n ∧ d*t^10000 ≤ t^k*n ∧
    GridCovers t n A ∧ 53000000 ≤ A ∧ d*t^4 ≤ t^A ∧ t^(A+3) ≤ d*t^b

theorem band_bill (big : 120000000 ≤ t) (low : t^73899000 < d) (dim : d ≤ t^74350000)
    (enough : 4 ≤ r) (space : k ≤ 73899000)
    (give : ∀ e, 73899000 < e → e ≤ 74350000 →
      GridCovers t (t^(e+10000-k)) (e+r)) :
    BandBill t d k (r+4) := by
  have tp : 0 < t := by omega
  have ex : ∃ e : ℕ, d ≤ t^e := ⟨_,dim⟩
  let e := Nat.find ex
  have hi : e ≤ 74350000 := Nat.find_min' ex dim
  have u : d ≤ t^e := Nat.find_spec ex
  have l : 73899000 < e := by
    by_contra! j
    exact low.not_ge (u.trans (Nat.pow_le_pow_right tp j))
  have p : t^(e-1) < d := lt_of_not_ge (Nat.find_min ex (by omega : e-1 < e))
  refine ⟨t^(e+10000-k),e+r,by positivity,?_,give e l hi,by omega,?_,?_⟩
  · rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ e+10000),pow_add]
    exact Nat.mul_le_mul_right _ u
  · rw [pow_add]
    exact Nat.mul_le_mul u (Nat.pow_le_pow_right tp enough)
  · rw [show e+r+3=e-1+(r+4) by omega,pow_add]
    exact Nat.mul_le_mul_right _ p.le

end

/-! Two explicit budgets for the power tests at ratio 11 to 5. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Prior.middle_bill (cp : Prior H 1111112 4111134) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^73899000 < d) (dim : d ≤ t^74350000) :
    BandBill t d 7620000 17110204 := by
  refine band_bill (r:=17110200) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.peak_bill (cp : Prior H 1111112 4111134) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^73899000 < d) (dim : d ≤ t^74350000) :
    BandBill t d 13311000 9311304 := by
  refine band_bill (r:=9311300) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.long_bill (cp : Prior H 1111112 4111134) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^73899000 < d) (dim : d ≤ t^74350000) :
    BandBill t d 15660000 6092304 := by
  refine band_bill (r:=6092300) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.first_bill (cp : Prior H 1111112 4111134) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^73899000 < d) (dim : d ≤ t^74350000) :
    BandBill t d 20277000 830604 := by
  refine band_bill (r:=830600) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

end

/-! A band condition stated without any cost-plan data. -/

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
variable {x₀ A e r₀ : ℕ}

def LightAt (X : Rot E) (t k : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → finrank ℝ E*t^10000 ≤ t^k*n →
    ((bandLoss (angleBand X) n).card:ℝ) ≤ 1/10^24*dR E

omit [DecidableEq (Rot E)] in
theorem light_power (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^5000) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^5000 ≤ (t:ℝ)^10000 := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^5000)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by decide)
  have b : dR E*(t:ℝ)^10000 ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

end

/-! The count for conjugates of a word with light spectral bands, at actual dimension. -/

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
variable {x₀ A e r₀ : ℕ}

theorem FieldDesign.count_light (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (bill : BandBill t (finrank ℝ E) k A)
    (light : LightAt X t k)
    (v : AtMost ((relatives s B)^windowN t 26604773 η) T (heightN t 26601440) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26604773 η) T
      (heightN t 26601440) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(finrank ℝ E*t^A) := by
  obtain ⟨n,r,pn,l,grid,floor,inc,cost⟩ := bill.available
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  have b : FitsBands X plan := by
    unfold FitsBands
    rw [c]
    exact light n pn l
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (u.trans cost)))⟩

end

/-! The two uniform conjugate counts under the original pair of covered-product estimates. -/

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
variable {x₀ A e r₀ : ℕ}

def CountAt (D T : Finset (Rot E)) (η : ℝ) (t k b : ℕ) :=
  ∀ X, LightAt X t k →
    AtMost (D^windowN t 26604773 η) T (heightN t 26601440) X →
    ∀ A : Finset (Rot E), (∀ Y ∈ A, AtMost (D^windowN t 26604773 η) T
      (heightN t 26601440) Y) →
    UDSeparated A (2*gridTheta t) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A.card ≤ C.card*2^(finrank ℝ E*t^b)

def BothCounts (D T : Finset (Rot E)) (η : ℝ) (t : ℕ) :=
  CountAt D T η t 15660000 6092304 ∧ CountAt D T η t 7620000 17110204

theorem FieldDesign.peak_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    CountAt (relatives s B) T η t 13311000 9311304 := by
  intro X f x A w sep
  exact m.count_light z g (Prior.peak_bill cp b z.big z.high z.dim) f x w sep

theorem FieldDesign.first_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    CountAt (relatives s B) T η t 20277000 830604 := by
  intro X f x A w sep
  exact m.count_light z g (Prior.first_bill cp b z.big z.high z.dim) f x w sep

theorem FieldDesign.both_counts (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (_old : Earlier u) (_a : u ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    BothCounts (relatives s B) T η t := by
  constructor
  · intro X f x A w sep
    exact m.count_light z g (Prior.long_bill cp b z.big z.high z.dim) f x w sep
  intro X f x A w sep
  exact m.count_light z g (Prior.middle_bill cp b z.big z.high z.dim) f x w sep

theorem FieldData.counts [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η ∧
      BothCounts (relatives s B) T η t := by
  obtain ⟨T,Q,law,m⟩ := z.design
  exact ⟨T,Q,law,m,m.both_counts z g old a cp b⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end
