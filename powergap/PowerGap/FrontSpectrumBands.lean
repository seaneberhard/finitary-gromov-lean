/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpectralCode

/-! Weighted masses of spectral bands and the loss from discarding large bands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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

end Front
end BGT.Gap.Power.Rotations
