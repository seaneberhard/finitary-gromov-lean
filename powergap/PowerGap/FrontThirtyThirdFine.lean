/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyThirdQuietBoth
public import PowerGap.FrontThirtyThirdRaise

/-! Two projected trace bounds when there is no short scalar return. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyThird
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

open Sketch.Spectrum

theorem Platform.clear_light [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t 26388770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26388770)))
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t 26388770)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26388770)) (heightN t 1000*n))
    (avoid : ∀ i : ℕ, 0 < i → i ≤ t^7620021 → bias J (X^i) ≤ 1/100) :
    LightAt X t 7620000 := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  have valid : 3810000 ≤ 3810000 ∧ 3810000 ≤ 10138500 := by decide
  have u : ¬ Resonance J (t^(3810000+3810000)) X := by
    rintro ⟨i,w,p⟩
    obtain ⟨e,d⟩ := mem_Icc.mp w
    exact p.not_ge (avoid i e (d.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have pn : 0 < orderTime t 3810000 := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c := h.step z.units a valid one x (by decide : 3 ≤ 1000) (by decide) (r:=1) pn
  rcases power_choice a valid base u c P with small|⟨i,b⟩
  · have f := shifted_light a g v.2.1.trace z.high (by decide : 3810000+3810000 ≤ 73199000) small
    rwa [pow_one] at f
  obtain ⟨_,e,f,f'⟩ := b.strengths a u
  have y := power_inside a valid one x (by decide : 3 ≤ 1000) b.2.1
  have r := range_le one (Nat.mul_le_mul_right n (height_le a (by decide : 1000+1 ≤ 10000))) y
  have w : TwoTraces J (X^i) := by
    refine ⟨f.trans (by norm_num),?_⟩
    rw [bias,map_pow] at f'
    exact f'.trans (by norm_num)
  have l := m.quiet_both z g v.1.pos v.2.1 gain r w
  have d : invPower t 3810000 ≤ invPower t 7668000 := e.trans l.1
  have a₀ : 6000001 ≤ t := by omega
  have hi := invPower_gain a₀ (by decide : 3810000 < 7668000) (by norm_num : (2:ℝ) ≤ 6000001)
  exact False.elim (by linarith only [d,hi,invPower_pos a₀ 7668000])

theorem Platform.fine_trace [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t 26388770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26388770)))
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t 26388770)))
    (pay : CountAt (relatives s B) T η t 7620000 16943504)
    (a : LateAdvance (relatives s B) T J P t n (reachField η (tower t 26388770)) 13311000 18035300)
    (b : LateAdvance (relatives s B) T J P t n (reachField η (tower t 26388770)) 7620000 10236500)
    (p₀ : SpreadStep (relatives s B) T J P t n (reachField η (tower t 26388770)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26388770)) (heightN t 1000*n))
    (avoid : ∀ i : ℕ, 0 < i → i ≤ t^7620021 → bias J (X^i) ≤ 1/100) :
    |tau (P.starProjection*op X)| ≤ invPower t 9639000 ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t 9639000 := by
  have light := v.clear_light m z g base h gain x avoid
  have one : 1 ∈ relatives s B := rel_one z.ne
  have small (W : Rot E) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y)) :
      |tau (P.starProjection*op (W*X))| ≤ invPower t 9639000 := by
    apply le_of_not_gt
    intro hi
    have u := v.raise_test m z h g pay x light comm hi.le
    exact u.too_large a b h p₀ z.units v.2.1 z.big g base one z.high
  refine ⟨by simpa only [one_mul] using small 1 (fun Y _ => by rw [map_one];exact Commute.one_left _),?_⟩
  rcases (scalar_cases z.units).1 with blank|j
  · rw [blank,zero_mul,zero_mul,map_zero,abs_zero]
    exact (invPower_pos (by have := z.big;omega) _).le
  obtain ⟨W,w⟩ := rotation_of_unit j
  have k := small W (fun Y y => by rw [w];exact word_central z.left (in_range.mp (v.1.small.sub y)).1)
  have c := v.2.1.central m z (show LineScalar J K J from ⟨0,1,0,0,by simp⟩)
  rw [map_mul op,w,←mul_assoc,c] at k
  exact k

end ThirtyThird
end Front
end BGT.Gap.Power.Rotations
