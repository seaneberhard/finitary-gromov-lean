/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGaugeWords

/-! Obtain the one-band packing step from a bound on covered products. -/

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

end Front
end BGT.Gap.Power.Rotations
