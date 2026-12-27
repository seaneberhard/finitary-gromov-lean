/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTiltFit

/-! One common exceptional subspace permits iterated reductions of every small defect. -/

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


structure Turning (t p q : ℕ) (D T : Finset (Rot E)) (C : Submodule ℝ E)
    (δ : ℝ) : Prop where
  budget : (q:ℝ)*δ ≤ (tower t 22830000)⁻¹
  inWords : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ C, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  free : ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
    Fixed D id Q.starProjection δ →
      ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*(tower t 22830000)⁻¹*‖v‖
  drop : ∀ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E →
    ∀ W : E →L[ℝ] E, ∃ U ∈ D^q,
      ‖vec (tilted P U * Cᗮ.starProjection * W)‖^2*t ≤ ‖vec W‖^2

theorem FieldData.turning (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800))) (stop : k+36 ≤ t) :
    ∃ q T C, Turning t p q (relatives u B) T C (clockAt t η k) := by
  obtain ⟨law,q,short,bound,fixed⟩ := z.orient (relatives u B) (by omega : k+4 ≤ t)
  obtain ⟨C,T,_,_,_,cap,sub,sep,card,h,e⟩ := z.words _ keep (k+5+1) (by omega)
  have m : clockAt t η k ≤ clockAt t η (k+5+1) := by
    rw [clock_add (k:=k) (l:=6)]
    exact le_mul_of_one_le_right (z.positive k).le (one_le_pow₀ (tower_one _ _))
  refine ⟨q,T,C,bound,sub,sep,card,h,
    fun Q rq fq => e Q rq (fun _ hh => (fq _ hh).trans m),?_⟩
  intro P rk W
  have cov := tilt_cov law (by positivity : (0:ℝ) < (finrank ℝ P:ℝ)+1)
    (by simp : (finrank ℝ P:ℝ) ≤ (finrank ℝ P:ℝ)+1)
  have tp : (0:ℝ) < t := by exact_mod_cast z.room.1
  have a := z.clock_slot (by omega : k+5+1 ≤ t) (z.rigid _ keep) cap cov
    (normalize_fix (fixed P))
  exact turn_pick (rel_one keep.2.1) short tp
    (fun x hx => mean_limit (by positivity) (tilt_fit z.big z.high rk) tp (a x hx)) W


end Front
end BGT.Gap.Power.Rotations
