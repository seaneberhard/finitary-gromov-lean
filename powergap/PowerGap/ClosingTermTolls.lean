/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClosingArcRep
public import PowerGap.ClosingBulkCycle
public import PowerGap.ClosingJetSeparation
public import PowerGap.ClosingLocalProbes
public import PowerGap.ClosingPaymentChoices
public import PowerGap.ClosingPhaseAverage
public import PowerGap.ClosingPowerSieve
public import PowerGap.ClosingSummandActions
public import PowerGap.ClosingTermPrice
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.TraceBlock

/-! Apply the independent short packing estimate to the two sizes of blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}

variable {r b₀ B : ℕ}

def FastPilot (u : ℕ) : Prop := NestedScale u ∧ RangeThreeScale u

theorem fast_fee (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2490700) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*409344 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^101088 ≤ u^509050 :=
    cover_compare (r:=r) (x:=101088) (y:=509050) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^409344 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=409344) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,409344,2^(v^101088),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^409344)*b = 4*(u^r*b)*v^409344 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem range_three_fee (pilot : RangeThreeScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2745450) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*419178 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^91088 ≤ u^509050 :=
    cover_compare (r:=r) (x:=91088) (y:=509050) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^419178 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=419178) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,419178,2^(v^91088),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^419178)*b = 4*(u^r*b)*v^419178 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem first_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2571000 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d) (dmax : d ≤ u^(e+1)) (cap : d ≤ u^3000001)
    (cost : b*u^(e-509400) ≤ d) :
    TermPayment u (d*u^2061900) (2*u^(e-509400)) b := by
  have p := pow_pos (by omega : 0 < u) (e-509400)
  have q := (Nat.le_mul_of_pos_right b p).trans (cost.trans cap)
  have a : u^(e-509400)*b ≤ u^(e+1) := by rw [mul_comm];exact cost.trans dmax
  have h : u^(e+2061900) ≤ d*u^2061900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  exact fast_fee pilot.1 big (by omega) (by omega) q a h (by omega) (by omega)

theorem second_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2571000 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d)
    (cost : 4*b < u^(e-254650)+4*u^(e-509400)) :
    TermPayment u (d*u^2061900) b 1 := by
  have up : 0 < u := by omega
  have a : u^(e-254650)*1 ≤ u^(e-254650) := (mul_one _).le
  have h : u^(e+2061900) ≤ d*u^2061900 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  have f := range_three_fee pilot.2 big (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ u) : 1 ≤ u^3000001) a h (by omega) (by omega)
  have j := Nat.pow_le_pow_right up (by omega : e-509400 ≤ e-254650)
  exact f.mono le_rfl (by omega) le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The energy and payment inequalities in the high dimensional range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


structure TerminalSize (u d e a : ℕ) : Prop where
  big : 6000001 ≤ u
  high : 2571000 ≤ e
  stop : e ≤ 3000001
  floor : u^e ≤ d
  ceil : d ≤ u^(e+1)
  dim : d ≤ u^3000001
  pulse : 2*a+509500+2 ≤ 2*e
  cost : 2*a+2 ≤ e+2061900

theorem TerminalSize.prices (p : TerminalSize u d e a) (h : n ≤ 160*u^a) :
    u*u^3000001 ≤ d*u^2061900 ∧ d*u^509220 ≤ d*u^2061900 ∧
    n^2 ≤ d*u^2061900 ∧ n < d := by
  have b := p.big
  have up : 0 < u := by omega
  have f := p.high
  have c := p.cost
  have g := p.pulse
  have l := Nat.mul_le_mul_right (u^2061900) p.floor
  rw [← pow_add] at l
  have m := h.trans (Summand.step b (show a < a+1 by omega) (by decide))
  refine ⟨?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up (by decide)),?_,?_⟩
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  · refine (Nat.pow_le_pow_left m _).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  exact m.trans_lt ((Nat.pow_lt_pow_right (by omega : 1 < u) (by omega : a+1 < e)).trans_le p.floor)

theorem TerminalSize.room (p : TerminalSize u d e a) (h : n ≤ d) :
    (n:ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
  have g := p.big
  have m : (n:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr (h.trans p.dim)
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos g _) (power_pos g _),one_mul]
  refine (mul_le_mul_of_nonneg_right m (power_pos g _).le).trans ?_
  rw [power_mul]
  exact power_mono g (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Take the separated summands until the remainder has small cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Spectrum
variable {I : Type} [Fintype I] [DecidableEq I] {z : I → ℝ} {g w : ℝ}
  {m d : ℕ}

theorem Scattered.fill (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    {s : Finset I} (far : Rotations.Separated s z g) :
    ∃ c : Finset (Finset I), Selection z g m c ∧ (∀ t ∈ c, t ⊆ s) ∧
      c.card*m ≤ s.card ∧ 4*(s \ c.biUnion id).card < d+4*m := by
  by_cases many : d+4*m ≤ 4*s.card
  · obtain ⟨t,u,x,y,h⟩ := light.pack pos size far many
    have small : (s \ t).card < s.card := by
      rw [card_sdiff_of_subset u]
      have a := card_le_card u
      omega
    obtain ⟨c,b,f,i,j⟩ := Scattered.fill light pos size mp (separated_sdiff far h)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (Finset.mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    have rem : s \ (insert t c).biUnion id = (s \ t) \ c.biUnion id := by
      rw [Finset.biUnion_insert]
      ext a
      simp [and_assoc,not_or]
    refine ⟨insert t c,⟨?_,?_,?_⟩,?_,?_,by rw [rem];exact j⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact (e rfl).elim
      · exact z _ hj₀
      · exact (z _ hi₀).symm
      exact b.disjoint hi₀ hj₀ e
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,y⟩
      exact b.dims _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact b.gaps _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact u
      exact (f _ hi).trans sdiff_subset
    rw [card_insert_of_notMem ne,Nat.add_mul,one_mul]
    rw [card_sdiff_of_subset u] at i
    have a := card_le_card u
    omega
  refine ⟨∅,⟨?_,by simp,by simp⟩,by simp,by simp,by simpa using (lt_of_not_ge many)⟩
  intro i hi
  simp at hi
termination_by s.card

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The dimension left outside the regular summands, measured by the second moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {U : Rot E}
  {P : Submodule ℝ E} {δ ε w : ℝ} {m k d : ℕ}

namespace Spectrum
variable {Y₀ : Rot P}

theorem shadows_thin (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*(finrank ℝ E)^2 < d*m*k) :
    Scattered (angleValues Y₀) w d m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : (d:ℝ) ≤ 4*A.card := by exact_mod_cast large
  have h : 384*(dR E)^2 < (d:ℝ)*m*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr r)
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Turn the spectral mass bound into the two paid collections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [DecidableEq (Rot E)] in
theorem TerminalSize.choose [Nontrivial E] (p : TerminalSize u (finrank ℝ E) e h)
    (sh : Shadows P.subtypeₗᵢ W L (4*termE u 509240))
    (light : Disc.AtLevel u 509500 W)
    (near : commError P.starProjection W ≤ termE u 509240)
    (tiny : termE u 509240 < 1) (pilot : FastPilot u) :
    ∃ c : Finset (Finset (Spectrum.Axis P)),
      Spectrum.Selection (angleValues L) (invPower u 6000000) (u^(e-509400)) c ∧
      TermPayment u (finrank ℝ E*u^2061900) (2*u^(e-509400)) c.card ∧
      TermPayment u (finrank ℝ E*u^2061900) (univ \ c.biUnion id).card 1 := by
  have b := p.big
  have y := p.room P.finrank_le
  have thin := Spectrum.independent_scattering b (κ := 509240) (L₀ := 509500)
    (r := 509400) (M := 254650) (by decide) (by decide) p.ceil
    (by decide) (by decide) near tiny sh light
  have f : Rotations.Separated univ (angleValues L) (invPower u 6000000) :=
    fun _ _ j z => (z (mem_univ _)).elim
  have size : (Fintype.card (Spectrum.Axis P):ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
    rw [Fintype.card_fin];exact y
  obtain ⟨c,g,_,w,s⟩ := thin.fill (invPower_pos b _) size (by positivity) f
  rw [card_univ,Fintype.card_fin] at w
  exact ⟨c,g,first_fee pilot b p.high p.stop p.floor p.ceil p.dim (w.trans P.finrank_le),
    second_fee pilot b p.high p.stop p.floor s⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Recover the ambient distance from actions on a subspace and its complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

structure Both (P : Submodule ℝ E) (U : Rot E) (L : Rot P) (R : Rot Pᗮ) (ε : ℝ) : Prop where
  main : Shadows P.subtypeₗᵢ U L ε
  tail : Shadows Pᗮ.subtypeₗᵢ U R ε

section
omit [FiniteDimensional ℝ E]

theorem Both.mul (a : Both P U L R ε) (b : Both P V N T₀ δ) :
    Both P (U*V) (L*N) (R*T₀) (δ+ε) :=
  ⟨a.main.mul b.main,a.tail.mul b.tail⟩

theorem Both.inv (a : Both P U L R ε) : Both P U⁻¹ L⁻¹ R⁻¹ ε :=
  ⟨a.main.symm,a.tail.symm⟩

theorem Both.mono (a : Both P U L R ε) (h : ε ≤ δ) : Both P U L R δ :=
  ⟨shadows_relax a.main h,shadows_relax a.tail h⟩

theorem Both.one (P : Submodule ℝ E) (p : 0 ≤ ε) : Both P 1 1 1 ε := by
  constructor <;> intro v <;> simp [mul_nonneg p (norm_nonneg _)]

theorem main_distance
    (a : Shadows P.subtypeₗᵢ U L ε) (b : Shadows P.subtypeₗᵢ V N ε)
    (h : ud L N ≤ δ) (v : P) :
    ‖U (v:E)-V (v:E)‖ ≤ (2*ε+δ)*‖v‖ := by
  have q := ((op L-op N).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have t := three_distances (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
    (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at t
  exact t.trans ((add_le_add (add_le_add (a v) q) (b v)).trans_eq (by ring))

end

theorem Both.distance (a : Both P U L R ε) (b : Both P V N T₀ ε) (p : 0 ≤ ε)
    (h : ud L N ≤ δ) (w : ud R T₀ ≤ σ) : ud U V ≤ 4*ε+δ+σ := by
  have d := (ud.nonneg _ _).trans h
  have g := (ud.nonneg _ _).trans w
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have t := main_distance a.main b.main h (P.orthogonalProjectionOnto x)
  have y := main_distance a.tail b.tail w (Pᗮ.orthogonalProjectionOnto x)
  have i := t.trans (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) (by positivity))
  have j := y.trans (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) (by positivity))
  change ‖U x-V x‖ ≤ _
  calc
    _ = ‖(U (P.starProjection x)-V (P.starProjection x))+
        (U (Pᗮ.starProjection x)-V (Pᗮ.starProjection x))‖ := by
          rw [← add_sub_add_comm,← map_add,← map_add,starProjection_add_starProjection_orthogonal]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add i j).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! An orthogonal correction with exact actions on both subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

def halfGroup (P : Submodule ℝ E) : Subgroup (Rot E) :=
  subspaceGroup (fun _ : Unit => P)

omit [FiniteDimensional ℝ E] in
theorem half_action (P : Submodule ℝ E) :
    Actions (halfGroup P) (fun _ : Unit => actionAt P) :=
  actions_inside _

omit [FiniteDimensional ℝ E] in
theorem half_shadow (z : X ∈ halfGroup P) :
    Shadows P.subtypeₗᵢ X (actionAt P X) 0 :=
  (show actsInside P X from z ()).witness

omit [FiniteDimensional ℝ E] in
theorem lift_half (z : X ∈ halfGroup P) (a : ud U X ≤ σ) :
    Shadows P.subtypeₗᵢ U (actionAt P X) σ := by
  intro v
  have h : actsInside P X := z ()
  change ‖U (v:E) - (actionAt P X v : E)‖ ≤ _
  rw [← h.eq]
  exact ((op U-op X).le_opNorm (v:E)).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem terminal_correct (p : 0 ≤ ε) (tiny : 2*ε ≤ 1/2)
    (a : commError P.starProjection U ≤ ε) :
    ∃ X ∈ halfGroup P, X ∈ halfGroup Pᗮ ∧ ud U X ≤ 4*ε := by
  obtain ⟨X,v,w⟩ := summand_correction (R:=fun _ : Unit => P) (s:=univ)
    (fun _ _ _ _ => rfl) (fun _ _ => a) p (by simpa using tiny)
  have h := w () (mem_univ _)
  refine ⟨X,fun _ => acts_of_projection h,fun _ => acts_of_projection ?_,?_⟩
  · rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      mul_sub,sub_mul,mul_one,one_mul,h]
  simpa [ud] using v

omit [FiniteDimensional ℝ E] in
theorem half_joint (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) : Both P U (actionAt P X) (actionAt Pᗮ X) σ :=
  ⟨lift_half h a,lift_half w a⟩

omit [FiniteDimensional ℝ E] in
theorem half_joint_close (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) (b : ud (actionAt Pᗮ X) 1 ≤ δ) (dp : 0 ≤ δ) :
    Both P U (actionAt P X) 1 (σ+δ) :=
  ⟨shadows_relax (lift_half h a) (le_add_of_nonneg_right dp),shadows_update (lift_half w a) b⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Recording one column controls the restricted relative action of close pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_columns
    (a : Shadows P.subtypeₗᵢ U L σ) (b : Shadows P.subtypeₗᵢ V N σ)
    (c : ∀ x : P, ‖U (x:E)-V (x:E)‖ ≤ δ*‖x‖) (sp : 0 ≤ σ) (dp : 0 ≤ δ) :
    ud L N ≤ 2*σ+δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have h := three_distances (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
    (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map,norm_sub_rev (P.subtypeₗᵢ _),
    norm_sub_rev (P.subtypeₗᵢ _)] at h
  exact h.trans ((add_le_add (add_le_add (a v) (c v)) (b v)).trans_eq (by ring))

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

theorem TerminalScalar.labels (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (l : ℕ) :
    ∃ u : I → ℕ, (s.image u).card ≤ 2^((l+3)*finrank ℝ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, u i = u j → ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨v,h⟩ := p.base
  let g := fun i => f i (v:E)
  have n (i) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show g i = f i (v:E) from rfl,(f i).norm_map,Submodule.norm_coe,h]
  obtain ⟨u,num,col⟩ := realization s g ((2:ℝ)^l)⁻¹
  refine ⟨u,num.trans (unit_family_cost s g n l),fun i x j y w t => ?_⟩
  exact shadow_columns (b _ x) (b _ y) (p.column (a _ x _ y) t h
    (close_in_cell (by positivity) col i x j y w)) sp (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Monochromatic subfamilies for the main action and the complementary action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem shrink_label (h : s.Nonempty) (f : I → ℕ) (small : (s.image f).card ≤ k) :
    ∃ b, Shrink s b k ∧ ∀ i ∈ b, ∀ j ∈ b, f i = f j := by
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ small)
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  exact fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm

theorem TerminalScalar.shrink (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (ne : s.Nonempty) (l : ℕ) :
    ∃ t, Shrink s t (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ t, ∀ j ∈ t, ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨u,h,t⟩ := p.labels a b ep sp l
  obtain ⟨v,c,w⟩ := shrink_label ne u h
  exact ⟨v,c,fun i x j y => t i (c.1 x) j (c.1 y) (w _ x _ y)⟩

theorem tail_shrink (h : s.Nonempty) (f : I → Rot E) (l : ℕ) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E)^2)) ∧ Tight b f ((2:ℝ)^l)⁻¹ := by
  have u := unit_family_cost s (fun i => op (f i)) (fun _ _ => norm_op _) l
  rw [BGT.Walks.end_dim] at u
  exact shrink_cost h (by positivity) u

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A cheap complementary record upgrades weak separation to polynomial separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

theorem TerminalScalar.keep (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ud (f i) (f j))
    (small : 2*σ+δ ≤ ρ) (fine : 6*σ+2*ε+2*((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E+(finrank ℝ Pᗮ)^2))) ∧
      Tight b (fun i => actionAt Pᗮ (g' i)) ((2:ℝ)^l)⁻¹ ∧
      ∀ i ∈ b, ∀ j ∈ b, i ≠ j → δ < ud (g' i) (g' j) := by
  have y (i) (x : i ∈ s) := half_joint (left _ x) (right _ x) (corr _ x)
  obtain ⟨t,k,w⟩ := p.shrink a (g₀:=fun i => actionAt P (g' i))
    (fun i x => (y _ x).main) ep sp ne l
  obtain ⟨b,h,z⟩ := tail_shrink k.2.1 (fun i => actionAt Pᗮ (g' i)) l
  have m := k.trans h
  rw [← pow_add,← Nat.mul_add] at m
  refine ⟨b,m,z,?_⟩
  intro i x j q e
  by_contra! d
  have near : ud (f i) (f j) ≤ ρ := by
    have s₀ := ud.tri (f i) (g' i) (f j)
    have s₁ := ud.tri (g' i) (g' j) (f j)
    rw [ud.symm (g' j)] at s₁
    linarith only [s₀,s₁,corr i (m.1 x),corr j (m.1 q),small,d]
  have i₀ := w _ (h.1 x) _ (h.1 q) near
  exact (sep _ (m.1 x) _ (m.1 q) e).not_ge
    (((y _ (m.1 x)).distance (y _ (m.1 q)) sp i₀ (z _ x _ q)).trans (by linarith only [fine]))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Use a second column record to align the conjugates at high precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem terminal_turn (L N : Rot E) (W : Rot E) :
    ce (L⁻¹*N) W = ud (turn W L) (turn W N) := by
  unfold turn ce
  rw [← ud.left L,← ud.right N⁻¹]
  rw [ud.symm]
  congr 1 <;> group

theorem TerminalScalar.turns (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (w : Shadows P.subtypeₗᵢ W L σ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty) (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ ρ)
    (fine : 6*σ+2*ε+((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ b, ∀ j ∈ b, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ η := by
  let v := fun i => turn L (actionAt P (g' i))
  have h (i) (x : i ∈ s) :
      Shadows P.subtypeₗᵢ (turn W (f i)) (v i) (σ+(σ+σ)) := by
    have y := lift_half (left _ x) (corr _ x)
    exact (y.mul w).mul y.symm
  obtain ⟨b,r,t⟩ := p.shrink (f:=fun i => turn W (f i)) (g₀:=v) a h ep (by positivity) ne l
  refine ⟨b,r,fun i x j y => ?_⟩
  rw [terminal_turn]
  exact (t _ x _ y (tight _ (r.1 x) _ (r.1 y))).trans (by linarith only [fine])

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Word estimates for corrected rotations preserving the distinguished plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E]

theorem ud_pair_bound (h : ud U X ≤ ε) (k : ud V Y ≤ δ) :
    ud (U*V) (X*Y) ≤ ε+δ := by
  have a := ud.tri (U*V) (X*V) (X*Y)
  rw [ud.right,ud.left X V Y] at a
  exact a.trans (add_le_add h k)

structure MatchWord (D : Finset (Rot E)) (P : Submodule ℝ E) (L : Rot P)
    (X : Rot E) (ε δ : ℝ) : Prop where
  left : X ∈ halfGroup P
  right : X ∈ halfGroup Pᗮ
  lift : ∃ U ∈ D, ud U X ≤ ε
  align : ce (actionAt P X) L ≤ ε
  short : ud (actionAt Pᗮ X) 1 ≤ δ

variable [DecidableEq (Rot E)]

theorem MatchWord.mul
    (a : MatchWord D P L X ε δ) (b : MatchWord S P L Y σ τ) :
    MatchWord (D*S) P L (X*Y) (ε+σ) (δ+τ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  refine ⟨(halfGroup P).mul_mem a.left b.left,(halfGroup Pᗮ).mul_mem a.right b.right,
    ⟨U*V,mul_mem_mul u v,ud_pair_bound x y⟩,?_,?_⟩
  · rw [(half_action P).mul () a.left b.left]
    exact (ce.mul _ _ _).trans (add_le_add a.align b.align)
  rw [(half_action Pᗮ).mul () a.right b.right]
  exact (ud.unit_mul _ _).trans (add_le_add a.short b.short)

theorem match_words (a : ∀ X ∈ S, MatchWord D P L X ε δ)
    (k : ℕ) (X : Rot E) (x : X ∈ S^k) : MatchWord (D^k) P L X (k*ε) (k*δ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    subst X
    refine ⟨Subgroup.one_mem _,Subgroup.one_mem _,⟨1,by simp,by simp [ud]⟩,?_,?_⟩
    · rw [(half_action P).unit ()]
      simp [ce,ud]
    rw [(half_action Pᗮ).unit ()]
    simp [ud]
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih _ y).mul (a _ z)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Products of the chosen pairs preserve the alignment and keep short lifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I]
variable [DecidableEq (Rot E)]

theorem relative_match
    (inside : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ) (bound : σ+σ ≤ ε)
    (align : ∀ i ∈ s, ∀ j ∈ s, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ ε)
    (tight : Tight s (fun i => actionAt Pᗮ (g' i)) δ) :
    ∀ X ∈ relatives s g', MatchWord D P L X ε δ := by
  intro X x
  obtain ⟨i,a,j,b,rfl⟩ := unpack x
  have z := (halfGroup P).inv_mem (left i a)
  have y := (halfGroup Pᗮ).inv_mem (right i a)
  refine ⟨(halfGroup P).mul_mem z (left _ b),(halfGroup Pᗮ).mul_mem y (right _ b),
    ⟨_,inside _ a _ b,(ud_pair_bound ((ud.inv _ _).le.trans (corr _ a))
      (corr _ b)).trans bound⟩,?_,?_⟩
  · rw [(half_action P).mul () z (left _ b),(half_action P).inv () (left _ a)]
    exact align _ a _ b
  rw [(half_action Pᗮ).mul () y (right _ b),(half_action Pᗮ).inv () (right _ a),ud.unit_rel]
  exact tight _ a _ b

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Check the costs at the start and the end of the double transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem end_tolls (big : 6000001 ≤ u) (d : ℕ) :
    (↑(2^(u^509086):ℕ):ℝ)*termE u 509130 ≤ termE u 509120 ∧
    6*termE u 509120+2*termE u 509240 ≤ wordEps (u^509068) ∧
    2*termE u 509120+(2*termE u 509240+((2:ℝ)^(u^509110))⁻¹) ≤
      wordEps (101*u^509050) ∧
    (u^509110+3)*d ≤ d*u^509111 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 509086 < 509130)
      (by decide : 509120 < 509130) le_rfl
  have a := termE_mono big (by decide : 509110 ≤ 509120)
  have b := termE_mono big (by decide : 509110 ≤ 509240)
  have c := termE_gain big (by decide : 509068 < 509110) (by decide)
  have f := termE_pos u 509110
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 509068
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 509050 < 509068)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 509120+(2*termE u 509240+termE u 509110) ≤ termE u 509068
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 509110 < 509111)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^509110 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 509240 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 509240 ≤ 1/2 ∧ 4*termE u 509240+4*termE u 509240 ≤ termE u 509200 ∧
    6*(4*termE u 509240)+2*termE u 509240+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 509240)+2*termE u 509240+((2:ℝ)^(u^509220))⁻¹ ≤ termE u 509200 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 509240)
  have w := termE_mono big (by decide : 509220 ≤ 509240)
  have h := termE_gain big (by decide : 509200 < 509220) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 509240
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 509220 ≤ termE u 509200
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations.Closing
end
