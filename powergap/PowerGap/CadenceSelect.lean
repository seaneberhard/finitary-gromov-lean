/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CadenceGrid
public import PowerGap.FrontExtended

/-! Using the improved product estimate at four successive block sizes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes CycleScreen
set_option exponentiation.threshold 400000000

theorem CycleScreen.piece0 : ExtendedShape 73200006 73124000 27097000 := by
  constructor <;> decide

theorem CycleScreen.piece1 : ExtendedShape 73900000 73125000 26403170 := by
  constructor <;> decide

theorem CycleScreen.piece2 : ExtendedShape 74350000 73825000 26653340 := by
  constructor <;> decide

theorem CycleScreen.piece3 : ExtendedShape 74650000 74275000 26803510 := by
  constructor <;> decide

theorem CycleScreen.piece4 : ExtendedShape 74767000 74575000 26986680 := by
  constructor <;> decide

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}
set_option maxHeartbeats 2100000 in
theorem select_cadence (prior : Prior Q 1111112 4111134) (scale : CycleScreen.Scale t x)
    (floor : Q ≤ t) (dim : finrank ℝ E ≤ t^74767000)
    (high : 2^l ≤ G.card) (packed : Packed G) (nu : W.card ≤ 2^c)
    (cover : ∀ U ∈ (symmetric G)^(CycleScreen.long t), ∃ Z ∈ W, ‖op U - Z‖ ≤ ((CycleScreen.long t:ℝ)^100)⁻¹)
    (u₀ : CycleScreen.Allowance t u l c) :
    PairHit (extendedSchedule scale.toBase CycleScreen.piece1) (t^73200006) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (extendedSchedule scale.toBase CycleScreen.piece2) (t^73900000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (extendedSchedule scale.toBase CycleScreen.piece3) (t^74350000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (extendedSchedule scale.toBase CycleScreen.piece4) (t^74650000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) := by
  let b := scale.toBase
  have s := scale.span
  let δ := ((duration_p t 1506598 18:ℝ)^24)⁻¹
  have pos : 0 ≤ δ := by unfold δ; positivity
  have big : 80000 ≤ (duration_p t 1506598 18:ℝ) := s.casts.2.2.2.1
  have bp : 80000 ≤ duration_p t 1506598 18 := by exact_mod_cast big
  have tp := b.pos
  by_contra fail
  have m0 : ¬ Hit (extendedSchedule b CycleScreen.piece0) (t^73200006) (t^27187900)
      (duration_p t 1506598 18) G.attach (fun i => (i:Rot E)) := by
    rintro ⟨i,K,k₁,k₂,k₃,T,Z,L,R,_,_,lo,hi,_⟩
    exact lo.not_ge ((Nat.le_add_right _ _).trans hi)
  obtain ⟨m1,fail⟩ := not_or.mp fail
  obtain ⟨m2,fail⟩ := not_or.mp fail
  obtain ⟨m3,fail⟩ := not_or.mp fail
  have m4 := fail
  have layer0 : LayerBound G.attach (fun i => (i:Rot E)) (t^73200006) (t^73200006)
      (t^73124000) (t^27187900) (duration_p t 1506598 18) 0 3
      ((extendedSchedule scale.toBase CycleScreen.piece0).δ 0) (2*(δ/256)) := first_bound (σ:=δ/256) m0 bp (fun i idx => by
    obtain ⟨p,u⟩ := CycleScreen.piece0.precise b idx (by decide) big
    exact ⟨p,u.trans (by change δ/4096 ≤ δ/256; linarith only [pos])⟩)
    (Nat.pow_le_pow_right tp (by decide))
  have size1 := CycleScreen.piece1.next_size (σ:=δ/64) (z:=73124000) (e':=73123999)
    CycleScreen.piece0 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/64 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/64); linarith only [pos])
  have layer1 : LayerBound G.attach (fun i => (i:Rot E)) (t^73900000) (t^73200006)
      (t^73123999) (t^27187900) (duration_p t 1506598 18) 1 6
      ((extendedSchedule scale.toBase CycleScreen.piece1).δ 0) (2*(δ/64)) := size1.grow (k:=0) (c:=3)
    (by rw [show (δ/64)/2=2*(δ/256) by ring]; exact layer0) m1
  have size2 := CycleScreen.piece2.next_size (σ:=δ/16) (z:=73123999) (e':=73123998)
    CycleScreen.piece1 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/16 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/16); linarith only [pos])
  have layer2 : LayerBound G.attach (fun i => (i:Rot E)) (t^74350000) (t^73200006)
      (t^73123998) (t^27187900) (duration_p t 1506598 18) 2 9
      ((extendedSchedule scale.toBase CycleScreen.piece2).δ 0) (2*(δ/16)) := size2.grow (k:=1) (c:=6)
    (by rw [show (δ/16)/2=2*(δ/64) by ring]; exact layer1) m2
  have size3 := CycleScreen.piece3.next_size (σ:=δ/4) (z:=73123998) (e':=73123997)
    CycleScreen.piece2 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/4 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/4); linarith only [pos])
  have layer3 : LayerBound G.attach (fun i => (i:Rot E)) (t^74650000) (t^73200006)
      (t^73123997) (t^27187900) (duration_p t 1506598 18) 3 12
      ((extendedSchedule scale.toBase CycleScreen.piece3).δ 0) (2*(δ/4)) := size3.grow (k:=2) (c:=9)
    (by rw [show (δ/4)/2=2*(δ/16) by ring]; exact layer2) m3
  have size4 := CycleScreen.piece4.next_size (σ:=δ) (z:=73123997) (e':=73123996)
    CycleScreen.piece3 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ); linarith only [pos])
  have layer4 : LayerBound G.attach (fun i => (i:Rot E)) (t^74767000) (t^73200006)
      (t^73123996) (t^27187900) (duration_p t 1506598 18) 4 15
      ((extendedSchedule scale.toBase CycleScreen.piece4).δ 0) (2*(δ)) := size4.grow (k:=3) (c:=12)
    (by rw [show (δ)/2=2*(δ/4) by ring]; exact layer3) m4
  have exp := (Nat.mul_pos (u₀.pos scale) (pow_pos scale.pos _)).trans_le u₀.high
  have nt : Nontrivial E := nontrivial_of_letters high exp
  obtain ⟨fees⟩ := u₀.fees scale
  have ap := (add_le_add scale.rescale (le_refl (2*(2*δ)))).trans s.other.1
  have last : ((2:ℝ)^(8*t^27118765))⁻¹+((2:ℝ)^(8*t^27118765))⁻¹ ≤
      invPower (t^74767000) 300 := by
    rw [s.casts.2.2.2.2]
    exact scale.last
  exact (scale.grid prior floor).no_cheap_chain scale.high (scale.window u₀)
    (scale.rich u) (u₀.sum_cost scale) dim scale.duration.1 (fees.carries dim nu cover)
    ap s.casts.2.2.2.2 last scale.duration.2 high exp packed (show t^74767000 ≤ t^1643004*t^73123996 by rw [← pow_add])
    (by positivity) (extendedSchedule b CycleScreen.piece4).initial (u₀.high_cost scale) layer4

end Front
end BGT.Gap.Power.Rotations
