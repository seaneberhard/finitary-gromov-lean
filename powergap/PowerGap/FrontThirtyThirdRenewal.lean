/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyThirdLateScreen
public import PowerGap.FrontThirtyThirdPhaseUnit
public import PowerGap.FrontThirtyThirdFine

/-! The later space supplies the real and complex conditions for all early relative words. -/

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
    (v : Platform (relatives s B) T t l (reachField η (tower t 26388770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t)
    (apart : heightN t 26120000*n ≤ l)
    (fixed : Fixed ((relatives s B)^(heightN t 150000*n*reachField η (tower t 26388770))) id
        P.starProjection (tower t 25920000)⁻¹)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26388770)))
    (gain : LateBound (relatives s B) T P t l (reachField η (tower t 26388770)))
    (base : divisorBase ≤ t)
    (hi : HighLaw (relatives s B) T J t l (reachField η (tower t 26388770)))
    (pay : CountAt (relatives s B) T η t 7620000 16943504)
    (r₁ : LateAdvance (relatives s B) T J P t l (reachField η (tower t 26388770)) 13311000 18035300)
    (r₂ : LateAdvance (relatives s B) T J P t l (reachField η (tower t 26388770)) 7620000 10236500)
    (p₀ : SpreadStep (relatives s B) T J P t l (reachField η (tower t 26388770)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26388770)) (heightN t 145000*n)) :
    Plane.CyclicSecondary P J t X := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have pl : n ≤ l := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) apart
  have e (i : ℕ) (h : i ≤ 2*t^15660000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26388770)) (heightN t 150000*n) := by
    have h₁ := h.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
      (pow_succ' t 15660000).symm)
    have h₂ : 15660001 ≤ t^2 := le_trans (by omega : 15660001 ≤ t)
      (Nat.le_self_pow (by decide) _)
    exact range_le o (move_index b (by decide : 3 ≤ 145000)
      (by decide : 145000 < 150000) h₁ h₂ n) (range_pow o x i)
  have f (i : ℕ) (h : i ≤ t^15660000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26388770)) (heightN t 150000*l) :=
    range_le o (Nat.mul_le_mul_left _ pl) (e i (by omega))
  refine ⟨?_,?_,?_⟩
  · constructor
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
    have w : heightN t 150000*n ≤ heightN t 10000*l := by
      exact (Nat.mul_le_mul_right n (height_le b (by decide : 150000 ≤ 26120000))).trans
        (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
    refine m.quiet_both z g v.1.pos v.2.1 gain (range_le o w (e i (by omega))) ⟨a.trans (by norm_num),?_⟩
    rw [bias,map_pow] at c
    exact c.trans (by norm_num)
  · intro i h y
    rw [←pow_add] at h
    have h₂ : 23280021 ≤ t^2 := le_trans (by omega : 23280021 ≤ t)
      (Nat.le_self_pow (by decide) _)
    have w := range_le o (move_index b (by decide : 3 ≤ 145000)
      (by decide : 145000 < 150000) h h₂ n) (range_pow o x i)
    exact (high _ w y).trans (by norm_num)
  intro i h c
  have w : heightN t 150000*n ≤ heightN t 1000*l :=
    (Nat.mul_le_mul_right n (height_le b (by decide : 150000 ≤ 26120000))).trans
      (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
  exact v.fine_trace m z g base hi gain pay r₁ r₂ p₀ (range_le o w (e i (by omega))) c

theorem FieldDesign.renewal
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26345772)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26388770))) :
    CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26388770)) (heightN t 140000*n)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  obtain ⟨l,P,μ,A,C,hl,v,f⟩ := m.second_platform z g pn sn
  have h := v.2.1.preserves m z
  have pr : Plane.Preserves P J := fun x => congrArg (fun M : E →L[ℝ] E => M x) h.eq
  have sym := relatives_inv s B
  have pay := m.peak_count z g cp b
  have pay₃ : CountAt (relatives s B) T η t 7620000 16943504 := by
    intro X k w A r sep
    exact m.count_light z g (Prior.middle_bill cp b z.big z.high z.dim) k w r sep
  have spread := m.spreads z g v.1.pos v.2.1
  have amp : TwoGains (relatives s B) T P t l (reachField η (tower t 26388770)) (Nat.log 2 A.card) :=
    ⟨v.amplify a g o sym rate_peak pay,v.amplify a g o sym rate_middle pay₃⟩
  have hi := (m.square z g v.1.pos).high amp v.2.1 spread o a
  have r₁ := v.late_advance m z hi g rate_peak pay
  have r₂ := v.late_advance m z hi g rate_middle pay₃
  have gain := late_bound r₁ r₂ hi spread z.units v.2.1 a g base o z.high
  intro S sub safe thin large
  refine Plane.cyclic_avoids_returns a base z.units pr S id ?_ thin ?_ (v.2.1.full_rank a)
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le)
    (z.dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) large
  · intro X x Y y
    have j := safe _ x _ y
    exact ⟨j.central,j.flat⟩
  intro X x Y y _
  exact v.secondary m z g hl f high gain base hi pay₃ r₁ r₂ spread
    (range_pair a o (relatives_inv s B)
    (by decide : 3 ≤ 140000) (by decide : 140000 < 145000) (sub x) (sub y))

end ThirtyThird
end Front
end BGT.Gap.Power.Rotations
