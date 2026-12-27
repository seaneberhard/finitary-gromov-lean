/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSquash

/-! Compression of a supported harmonic covariance. No assumptions about its partial traces are needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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

theorem Selected.compress_pair (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y))
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (↑(t^31499700:ℕ):ℝ)*θ)
    (fit : ((finrank ℝ E:ℝ)^2)^2*(g⁻¹*ε) ≤ σ)
    (sp : 0 ≤ σ) (small : 4*σ ≤ testScale t * rankTime t k η i) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤
      2*(171*((power t 11200000)⁻¹)^2)^2 + 2*(θ+(finrank ℝ E:ℝ)^2*g) := by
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


end Front
end BGT.Gap.Power.Rotations
