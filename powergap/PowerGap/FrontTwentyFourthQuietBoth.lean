/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFourthCommEnd

/-! Control the two parts of the complex trace by inserting a commuting rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentyFourth
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped commutatorElement

omit [DecidableEq (Rot E)] in
theorem rotation_of_unit (j : Imaginary J) : ∃ W : Rot E, op W = J := by
  have s (x : E) : J (J x) = -x := by
    change (J*J) x = -x
    rw [j.square]
    rfl
  have r (x : E) : ‖J x‖ ≤ ‖x‖ :=
    (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) j.norm)
  let g : E ≃ₗ[ℝ] E :=
    { toLinearMap := J.toLinearMap
      invFun := fun x => -J x
      left_inv := fun x => by change -J (J x) = x; rw [s,neg_neg]
      right_inv := fun x => by change J (-J x) = x; rw [map_neg,s,neg_neg] }
  let W : Rot E := { toLinearEquiv := g
                     norm_map' := fun x => le_antisymm (r x) (by
                       have u := r (J x)
                       rw [s,norm_neg] at u
                       exact u) }
  exact ⟨W,by ext x; rfl⟩

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem drop_phase {W : Rot E} (c : Commute (op W) (op Y)) :
    ⁅X*W,Y⁆ = ⁅X,Y⁆ := by
  have u : W*Y = Y*W := by
    ext x
    exact congrArg (fun M : E →L[ℝ] E => M x) c.eq
  rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,mul_assoc X W Y,u,
    ← mul_assoc X Y W,← mul_assoc (X*Y*W) W⁻¹ X⁻¹,mul_inv_cancel_right]

theorem FieldDesign.quiet_both [Nontrivial E]
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t 26739110)) Q P)
    (gain : Amplify (relatives s B) T P t n (reachField η (tower t 26739110)) H 9900000 13397800)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26739110)) (heightN t 150000*n))
    (b : TwoTraces J X) :
    |tau (P.starProjection*op X)| ≤ invPower t 2990000 ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t 2990000 := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  have small (Z : Rot E) (phase : ∀ Y, Commute J (op Y) → ⁅Z,Y⁆ = ⁅X,Y⁆) :
      |tau (P.starProjection*op Z)| ≤ invPower t 2990000 := by
    apply le_of_not_gt
    intro hi
    obtain ⟨i,r,j,f⟩ := comm_atom z.big (by decide : 2990000 ≤ 4000000) c hi.le p y
    have t₁ := m.diffs o (relatives_inv s B) r
    have u := word_central z.left t₁
    rw [phase _ u] at f
    have h := range_comm z.big o (relatives_inv s B) pn (by decide : 3 ≤ 150000) x t₁
    have l := range_le o (Nat.mul_le_mul_right n
      (height_le z.big (by decide : 150000+1 ≤ 200000))) h
    exact (gain.excludes l (v i.2 u j)
      (by decide : 2990000+2990000+1000 ≤ 40000000) (by decide)).not_ge f
  refine ⟨small X (fun _ _ => rfl),?_⟩
  rcases (scalar_cases z.units).1 with blank|j
  · rw [blank,zero_mul,zero_mul,map_zero,abs_zero]
    exact (invPower_pos (by have := z.big;omega) _).le
  obtain ⟨W,r⟩ := rotation_of_unit j
  have k := small (X*W) (fun _ y => drop_phase (by rw [r];exact y))
  rw [map_mul op] at k
  rw [mul_assoc,tau_comm J]
  rw [←mul_assoc,r] at k
  exact k

end TwentyFourth
end Front
end BGT.Gap.Power.Rotations
