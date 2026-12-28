/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFourthLateScreen
public import PowerGap.FrontTwentyFourthPhaseUnit
public import PowerGap.FrontTwentyFourthQuietBoth

/-! The later space supplies the real and complex conditions for all early relative words. -/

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

open Sketch.Spectrum

theorem Shield.full_rank (v : Shield D t n q Q P) (big : 120000000 ≤ t) :
    finrank ℝ E ≤ 2*finrank ℝ P := by
  have w : 2 ≤ t^70000 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
  have o := (Nat.mul_le_mul_left (finrank ℝ Pᗮ) w).trans v.rk
  have u := P.finrank_add_finrank_orthogonal
  omega

theorem Shield.preserves (v : Shield (relatives s B) t n q Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η) :
    Commute P.starProjection J :=
  v.central m z (show LineScalar J K J from ⟨0,1,0,0,by simp⟩)

theorem Platform.secondary [Nontrivial E]
    (v : Platform (relatives s B) T t l (reachField η (tower t 26739110)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t)
    (pl : n ≤ l)
    (fixed : Fixed ((relatives s B)^(heightN t 150000*n*reachField η (tower t 26739110))) id
        P.starProjection (tower t 26000000)⁻¹)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26739110)))
    (gain : Amplify (relatives s B) T P t l (reachField η (tower t 26739110)) H 9900000 13397800)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26739110)) (heightN t 145000*n)) :
    Plane.Secondary P J t X := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have e (i : ℕ) (h : i ≤ 2*t^12740000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26739110)) (heightN t 150000*n) := by
    have h₁ := h.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
      (pow_succ' t 12740000).symm)
    have h₂ : 12740001 ≤ t^2 := le_trans (by omega : 12740001 ≤ t)
      (Nat.le_self_pow (by decide) _)
    exact range_le o (move_index b (by decide : 3 ≤ 145000)
      (by decide : 145000 < 150000) h₁ h₂ n) (range_pow o x i)
  have f (i : ℕ) (h : i ≤ t^12740000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26739110)) (heightN t 150000*l) :=
    range_le o (Nat.mul_le_mul_left _ pl) (e i (by omega))
  constructor
  · have g₀ := range_le o (Nat.mul_le_mul_right n (height_le b (by decide : 145000 ≤ 150000))) x
    exact fixed X (in_range.mp g₀).1
  · exact fun i h z₀ => (high _ (e i h) z₀).trans (by norm_num)
  · intro i h y
    have u := high _ (e i (by omega)) y
    have gap : ‖frame (deviation J (X^i))‖ ≤ 1/10^12 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [deviation_square z.units]
      nlinarith only [u,sq_nonneg (bias J (X^i)-1)]
    obtain ⟨N,a,c,_,d⟩ := v.2.1.approx m z (f i h) (v.mid b (by decide)) v.1.pos
      (v.mid b (by decide)) (LineScalar.of_complex _ _ _) gap
    have hp := v.2.1.full_rank b
    have ep : 0 < finrank ℝ E := finrank_pos
    exact scalar_phase z.units (by omega) a c (word_central z.left (in_range.mp (f i h)).1)
      (v.2.1.preserves m z) d (inv_const b (by decide) (by decide) (by norm_num))
  intro i h a c
  refine m.quiet_both z g v.1.pos v.2.1 gain (f i h) ⟨a.trans (by norm_num),?_⟩
  rw [bias,map_pow] at c
  exact c.trans (by norm_num)

theorem FieldDesign.renewal
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (cp : Prior r 1176471 4176495) (b : r ≤ t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26696112)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26739110))) :
    CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26739110)) (heightN t 140000*n)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  obtain ⟨l,P,μ,A,C,hl,v,f⟩ := m.second_platform z g pn sn
  have pl : n ≤ l := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) hl
  have h := v.2.1.preserves m z
  have pr : Plane.Preserves P J := fun x => congrArg (fun M : E →L[ℝ] E => M x) h.eq
  have gain := v.amplify a g o (relatives_inv s B) rate_peak (m.peak_count z g cp b)
  intro S sub safe thin large
  refine Plane.avoids_returns a z.units pr S id ?_ thin ?_ (v.2.1.full_rank a)
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le)
    (z.dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) large
  · intro X x Y y
    have j := safe _ x _ y
    exact ⟨j.central,j.flat⟩
  intro X x Y y _
  exact v.secondary m z g pl f high gain (range_pair a o (relatives_inv s B)
    (by decide : 3 ≤ 140000) (by decide : 140000 < 145000) (sub x) (sub y))

end TwentyFourth
end Front
end BGT.Gap.Power.Rotations
