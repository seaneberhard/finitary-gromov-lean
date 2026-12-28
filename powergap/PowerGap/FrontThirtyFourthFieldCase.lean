/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFourthFieldFine

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Remaining matrix question on one scalar space, after removing the selection parameters and ambient group. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

def CommonWords (t p : ℕ) (D : Finset (Rot E)) (J K : E →L[ℝ] E) (η : ℝ) :=
  ∀ k : ℕ, k+30 ≤ t →
    let c := tower t 26638940
    ∃ (P : Submodule ℝ E) (T : Finset (Rot E)), finrank ℝ P ≤ t^73825000 ∧
      forbidden J K P = P ∧
      Fixed D id P.starProjection (η*c^(k+30)) ∧
      Captures D id (t^73825000) (η*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
        Fixed D id Q.starProjection (η*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖

structure FieldData (t p : ℕ) (s : Finset I) (B : I → Rot E)
    (J K : E →L[ℝ] E) (η : ℝ) : Prop where
  big : 120000000 ≤ t
  high : t^73899000 < finrank ℝ E
  dim : finrank ℝ E ≤ t^74350000
  large : tower t 26638940 ≤ (p:ℝ)
  low : (tower t 27187998)⁻¹ ≤ η
  small : η*tower t 26648940 ≤ ((p:ℝ)^24)⁻¹
  ne : s.Nonempty
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  rigid : ∀ u, Shrink s u (2^(t^101012800)) →
    Rigid (relatives u B) (fun U => op U) (t^73825000) (η*tower t 26648940)
  scalar : ∀ u, Shrink s u (2^(t^101012800)) → ∀ b ∈ u, ∀ Y,
    Rotations.Controlled u (fun i => (B b)⁻¹*B i) Y (η*tower t 26648940) →
      Fits Y J K (t^73825000) (tower t 26638940)⁻¹
  words : ∀ u, Shrink s u (2^(t^101012800)) →
    CommonWords t p (relatives u B) J K η
  cover : ∃ C : Finset (E →L[ℝ] E), C.card ≤ 2^(t^125500000) ∧
    ∀ X ∈ (relatives s B)^((2^(t^26638940))*reachField η (tower t 26638940)),
      ∃ A ∈ C, ‖op X-A‖ ≤ 5*(tower t 26638940)⁻¹

def FieldCase (t : ℕ) : Prop :=
  ∃ (p : ℕ) (I : Type) (_ : Finite I) (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E))
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (η : ℝ),
      FieldData t p s B J K η

end

/-! Passing to the residual scalar problem, including every quantitative requirement. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.residual :
    FieldData t (duration_p t w 18) v₁ D₁ J₁ K₁ (st.frames.track h) := by
  have a := st.index
  have f := cut.limits.2.2
  refine ⟨st.big,cut.size.1,cut.size.2.1.trans st.dim,?_,st.base.trans cut.time.2.1,
    ?_,cut.remain.2.1,cut.units,cut.left,cut.right,?_,?_,?_,?_⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact f.trans ((sub_le_self ρ (by have := cut.time.1; positivity)).trans st.top)
  · intro u hu P fixed
    exact cut.rigid hu P (fun _ hi => (fixed _ hi).trans f)
  · exact fun _ hu b hb => (cut.cells_all hu b hb).2
  · exact fun _ hu _ small => cut.simultaneous hu small
  exact cut.fine Subset.rfl (by rw [Nat.cast_pow,Nat.cast_ofNat,tower])

end

/-! The same explicit scalar obstruction at ratio 11/5 from the preliminary estimates. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Remains.scalar (a : Remains t w) : FieldCase t := by
  obtain ⟨F,f₁,f₂,f₃,f₄,G,W,E,e₁,e₂,e₃,s,B,L,R,δ,ρ,st⟩ := a
  obtain ⟨h,E',g₁,g₂,g₃,v,D,M,N,J,K,cut⟩ := st.scalar
  classical
  exact ⟨duration_p t w 18,↥G,inferInstance,E',g₁,g₂,g₃,inferInstance,
    v,D,J,K,st.frames.track h,Chosen.residual cut⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
