/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMomentTest

/-! The large separated set and the averaging law share one field and one exceptional space. -/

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



structure FieldDesign (t p : ℕ) (D T : Finset (Rot E)) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (law : Law E) (η : ℝ) : Prop where
  rank : finrank ℝ Q ≤ t^53935000
  field : forbidden J K Q = Q
  fix : Fixed D id Q.starProjection (clockAt t η 36)
  words : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  short : ∃ q, law.Short D q ∧ q ≤ reachField η (tower t 22830000)
  test : LeftMoments law Q J K (t^13350000) (tower t 22820000)⁻¹

variable [Finite I]

theorem FieldData.design (z : FieldData t p s B J K η) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η := by
  have h := z.big
  obtain ⟨Q,T,rk,f,fix,cap,w,a,m,q,_⟩ := z.words s (stay z.ne _) 6 (by omega)
  obtain ⟨law,n,sh,fee,test⟩ := z.short_comparison (relatives s B)
  have acc : Captures (relatives s B) id (t^53935000) (clockAt t η 6) (tower t 22825000)⁻¹ Q :=
    fun P r g x u e => (cap P r g x u e).trans (law_accuracy z.big)
  obtain ⟨b,step⟩ := z.full_removal (by omega : 6+37 ≤ t) acc (inv_nonneg.mpr (tower_pos _ _).le)
  exact ⟨T,Q,law,rk,f,fix,w,a,m,q,⟨n,sh,fee⟩,z.test_moments b step test⟩

end Front
end BGT.Gap.Power.Rotations
