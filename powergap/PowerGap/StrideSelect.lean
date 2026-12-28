/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.StrideGrid

/-! Using the improved product estimate at five successive block sizes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes Runway
set_option exponentiation.threshold 400000000

theorem Runway.piece0 : Shape 66000000 65920000 27097000 := by
  constructor <;> decide

theorem Runway.piece1 : Shape 67760000 65925000 25343170 := by
  constructor <;> decide

theorem Runway.piece2 : Shape 68590000 67685000 26273340 := by
  constructor <;> decide

theorem Runway.piece3 : Shape 69000000 68515000 26693510 := by
  constructor <;> decide

theorem Runway.piece4 : Shape 69220000 68925000 26883680 := by
  constructor <;> decide

theorem Runway.piece5 : Shape 69329400 69145000 26994450 := by
  constructor <;> decide

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}
set_option maxHeartbeats 1400000 in
theorem select_refined (prior : Prior Q 1195220 4195244) (scale : Runway.Scale t x)
    (floor : Q ≤ t) (dim : finrank ℝ E ≤ t^69329400)
    (high : 2^l ≤ G.card) (packed : Packed G) (nu : W.card ≤ 2^c)
    (cover : ∀ U ∈ (symmetric G)^(Runway.long t), ∃ Z ∈ W, ‖op U - Z‖ ≤ ((Runway.long t:ℝ)^100)⁻¹)
    (u₀ : Runway.Allowance t u l c) :
    PairHit (splitSchedule scale.toBase Runway.piece1) (t^66000000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase Runway.piece2) (t^67760000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase Runway.piece3) (t^68590000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase Runway.piece4) (t^69000000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase Runway.piece5) (t^69220000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) := by
  let b := scale.toBase
  have g := Runway.profile
  have s := b.span_p g
  let δ := ((duration_p t 1506598 18:ℝ)^24)⁻¹
  have pos : 0 ≤ δ := by unfold δ; positivity
  have big : 80000 ≤ (duration_p t 1506598 18:ℝ) := s.casts.2.2.2.1
  have bp : 80000 ≤ duration_p t 1506598 18 := by exact_mod_cast big
  have tp := b.pos
  by_contra fail
  have m0 : ¬ Hit (splitSchedule b Runway.piece0) (t^66000000) (t^27187900)
      (duration_p t 1506598 18) G.attach (fun i => (i:Rot E)) := by
    rintro ⟨i,K,k₁,k₂,k₃,T,Z,L,R,_,_,lo,hi,_⟩
    exact lo.not_ge ((Nat.le_add_right _ _).trans hi)
  obtain ⟨m1,fail⟩ := not_or.mp fail
  obtain ⟨m2,fail⟩ := not_or.mp fail
  obtain ⟨m3,fail⟩ := not_or.mp fail
  obtain ⟨m4,fail⟩ := not_or.mp fail
  have m5 := fail
  have layer0 : LayerBound G.attach (fun i => (i:Rot E)) (t^66000000) (t^66000000)
      (t^65920000) (t^27187900) (duration_p t 1506598 18) 0 3
      ((splitSchedule scale.toBase Runway.piece0).δ 0) (2*(δ/1024)) := first_bound (σ:=δ/1024) m0 bp (fun i idx => by
    obtain ⟨p,u⟩ := Runway.piece0.precise b idx (by decide) big
    exact ⟨p,u.trans (by change δ/4096 ≤ _; linarith only [pos])⟩)
    (Nat.pow_le_pow_right tp (by decide))
  have size1 := Runway.piece1.next_size (σ:=δ/256) (z:=65920000) (e':=65919999)
    Runway.piece0 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/256 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/256); linarith only [pos])
  have layer1 : LayerBound G.attach (fun i => (i:Rot E)) (t^67760000) (t^66000000)
      (t^65919999) (t^27187900) (duration_p t 1506598 18) 1 6
      ((splitSchedule scale.toBase Runway.piece1).δ 0) (2*(δ/256)) := size1.grow (k:=0) (c:=3)
    (by rw [show (δ/256)/2=2*(δ/1024) by ring]; exact layer0) m1
  have size2 := Runway.piece2.next_size (σ:=δ/64) (z:=65919999) (e':=65919998)
    Runway.piece1 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/64 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/64); linarith only [pos])
  have layer2 : LayerBound G.attach (fun i => (i:Rot E)) (t^68590000) (t^66000000)
      (t^65919998) (t^27187900) (duration_p t 1506598 18) 2 9
      ((splitSchedule scale.toBase Runway.piece2).δ 0) (2*(δ/64)) := size2.grow (k:=1) (c:=6)
    (by rw [show (δ/64)/2=2*(δ/256) by ring]; exact layer1) m2
  have size3 := Runway.piece3.next_size (σ:=δ/16) (z:=65919998) (e':=65919997)
    Runway.piece2 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/16 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/16); linarith only [pos])
  have layer3 : LayerBound G.attach (fun i => (i:Rot E)) (t^69000000) (t^66000000)
      (t^65919997) (t^27187900) (duration_p t 1506598 18) 3 12
      ((splitSchedule scale.toBase Runway.piece3).δ 0) (2*(δ/16)) := size3.grow (k:=2) (c:=9)
    (by rw [show (δ/16)/2=2*(δ/64) by ring]; exact layer2) m3
  have size4 := Runway.piece4.next_size (σ:=δ/4) (z:=65919997) (e':=65919996)
    Runway.piece3 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/4 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/4); linarith only [pos])
  have layer4 : LayerBound G.attach (fun i => (i:Rot E)) (t^69220000) (t^66000000)
      (t^65919996) (t^27187900) (duration_p t 1506598 18) 4 15
      ((splitSchedule scale.toBase Runway.piece4).δ 0) (2*(δ/4)) := size4.grow (k:=3) (c:=12)
    (by rw [show (δ/4)/2=2*(δ/16) by ring]; exact layer3) m4
  have size5 := Runway.piece5.next_size (σ:=δ) (z:=65919996) (e':=65919995)
    Runway.piece4 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ); linarith only [pos])
  have layer5 : LayerBound G.attach (fun i => (i:Rot E)) (t^69329400) (t^66000000)
      (t^65919995) (t^27187900) (duration_p t 1506598 18) 5 18
      ((splitSchedule scale.toBase Runway.piece5).δ 0) (2*(δ)) := size5.grow (k:=4) (c:=15)
    (by rw [show (δ)/2=2*(δ/4) by ring]; exact layer4) m5
  have exp := (Nat.mul_pos (u₀.pos scale) (pow_pos scale.pos _)).trans_le u₀.high
  have nt : Nontrivial E := nontrivial_of_letters high exp
  obtain ⟨fees⟩ := u₀.fees scale
  have ap := (add_le_add scale.rescale (le_refl (2*(2*δ)))).trans s.other.1
  have last : ((2:ℝ)^(8*t^27118765))⁻¹+((2:ℝ)^(8*t^27118765))⁻¹ ≤
      invPower (t^69329400) 300 := by
    rw [s.casts.2.2.2.2]
    exact scale.last
  exact (scale.grid prior floor).no_cheap_chain scale.high (scale.window u₀)
    (scale.rich u) (u₀.sum_cost scale) dim scale.duration.1 (fees.carries dim nu cover)
    ap s.casts.2.2.2.2 last scale.duration.2 high exp packed (show t^69329400 ≤ t^3409405*t^65919995 by rw [← pow_add])
    (by positivity) (splitSchedule b Runway.piece5).initial (u₀.high_cost scale) layer5

end Front
end BGT.Gap.Power.Rotations
