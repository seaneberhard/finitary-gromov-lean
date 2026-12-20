/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DirectionalTest

/-! Pass from a single cap test on the weak space to one short word in the original alphabet. The same lift preserves all earlier input directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq (Rot E)] in
theorem relative_mono (B : I → Rot F) (sub : u ⊆ s) :
    (relatives u B)^n ⊆ (relatives s B)^n := by
  apply pow_subset_pow_left
  intro X h
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack h
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨sub hi,sub hj⟩,rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq (Rot E)]
    [DecidableEq (Rot F)] in
theorem Allowed.motion (a : Allowed big k n)
    (g : Shadows L U S (2*(n:ℝ)*(weak big).δ k)) (p : ‖x‖ = 1)
    (z : ‖S x-x‖ ≤ n*(tower t 19525)⁻¹) : ‖U (L x)-L x‖ ≤ testError t := by
  have e := g x
  rw [p,mul_one] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (S x)) _).trans ?_
  rw [← map_sub L,L.norm_map]
  linarith only [e,z,a.2.1,a.2.2]

theorem Counting.one_test [Finite I] (h : Counting big L D s B k q j a c) (sub : u ⊆ s)
    (spread : Disperses big k (relatives u B) x) (p : ‖x‖ = 1)
    (old : ∀ i, ‖v i‖ = 1)
    (slow : ∀ n : ℕ, ∀ U ∈ (relatives u B)^n, ∀ i, ‖U (v i)-v i‖ ≤ n*(tower t 19525)⁻¹)
    (d : Finset (Rot E)) (H : Rot E) :
    ∃ U ∈ D^testLength t, (∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t) ∧
      ∃ d' : Finset (Rot E), testFactor t^2*d'.card ≤ d.card ∧
        ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d' := by
  obtain ⟨n,room,S,r,d',cost,w⟩ :=
    spread (Rot E) d (fun Z => capAxis L x (Z*H)) (fun Z _ => capAxis_bound _ p _)
  obtain ⟨U,y,g⟩ := h.lift n S (relative_mono B sub r)
  refine ⟨U,pow_subset_pow_right h.one room.1 y,
    fun i => room.motion g (old i) (slow n S r i),d',cost,?_⟩
  intro Z hz passed
  have e := g x
  rw [p,mul_one] at e
  exact w Z hz (pass_axis big passed p (e.trans room.2.1))

end Sketch
end BGT.Gap.Power.Rotations
