/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClosingAngleSeparation
public import PowerGap.ClosingJetSeparation
public import PowerGap.ClosingLocalFitCount
public import PowerGap.ClosingLocalLadder
public import PowerGap.ClosingLocalProbes
public import PowerGap.ClosingPowerSieve
public import PowerGap.ClosingTermPrice
public import PowerGap.ClosingTermTolls
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar

/-! The two polynomial separations both fit into the scalar neighbourhood. -/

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


theorem terminal_radius (big : 6000001 ≤ u) :
    4*termE u 509120+4*invPower (u^18000000) 5 ≤ invPower u 72000000 ∧
    4*termE u 509130+invPower (u^18000000) 5 ≤ invPower (u^17000000) 5 ∧
    2*(4*termE u 509240)+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    termE u 509180+invPower (u^17000000) 5 ≤ invPower u 72000000 := by
  rw [terminal_metric,terminal_metric]
  have a := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 509120)
  have b := invPower_gain big (by decide : 85000000 < 90000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have c := invPower_gain big (by decide : 72000000 < 85000000)
    (by norm_num : (100:ℝ) ≤ 6000001)
  have p := termE_pos u 509120
  have v := termE_mono big (by decide : 509120 ≤ 509130)
  have w := termE_mono big (by decide : 509120 ≤ 509240)
  have z := termE_mono big (by decide : 509120 ≤ 509180)
  change 4*termE u 509120+4*invPower u 90000000 ≤ invPower u 72000000 ∧
    4*termE u 509130+invPower u 90000000 ≤ invPower u 85000000 ∧
    2*(4*termE u 509240)+invPower u 85000000 ≤ invPower u 72000000 ∧
    termE u 509180+invPower u 85000000 ≤ invPower u 72000000
  constructor <;> [skip;constructor <;> [skip;constructor]] <;>
    linarith only [a,b,c,p,v,w,z]

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Select a paired alphabet while accounting for each record separately. -/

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

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

def frontPrice (u r d : ℕ) := (u^40+3)*(d+r^2)+(u^509220+3)*d

set_option maxHeartbeats 750000 in
theorem terminal_front
    (p : TerminalScalar D J P (termE u 509240) (invPower u 72000000))
    (big : 6000001 ≤ u) (z : Shadows P.subtypeₗᵢ W L (4*termE u 509240))
    (pair : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ T) (inside : T ⊆ D)
    (turns : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ 4*termE u 509240)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fixedR u < ud (f i) (f j))
    (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ invPower u 72000000) :
    ∃ b, Shrink s b (2^(frontPrice u (finrank ℝ Pᗮ) (finrank ℝ E))) ∧
      (∀ i ∈ b, ∀ j ∈ b, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) ∧
      ∀ X ∈ relatives b g', MatchWord T P L X (termE u 509200) (termE u 40) := by
  obtain ⟨_,_,_,bound,fine,margin,_⟩ := termE_small big
  have e := (termE_pos u 509240).le
  have r := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) e
  obtain ⟨h,v,y,d⟩ := p.keep (f:=f) e r (fun i x j b => inside (pair i x j b))
    left right corr ne sep (terminal_radius big).2.2.1 fine
  obtain ⟨b,x,c⟩ := p.turns (f:=f) (g':=g') e r z (fun i a j l => turns _ (v.1 a) _ (v.1 l))
    (fun _ a => left _ (v.1 a)) (fun _ a => corr _ (v.1 a)) v.2.1
    (fun _ a _ l => tight _ (v.1 a) _ (v.1 l)) margin
  have q := v.trans x
  rw [← pow_add] at q
  refine ⟨b,q,fun _ a _ l => d _ (x.1 a) _ (x.1 l),?_⟩
  exact relative_match (f:=f) (fun _ a _ l => pair _ (q.1 a) _ (q.1 l))
    (fun _ a => left _ (q.1 a)) (fun _ a => right _ (q.1 a))
    (fun _ a => corr _ (q.1 a)) bound c (y.sub x.1)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Near-identity words commute on the restricted action up to the error of the lifts. -/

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

theorem TerminalScalar.main_ce (p : TerminalScalar D J P ε ρ)
    (a : U ∈ D) (b : V ∈ D) (small : ud U 1 ≤ ρ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (c : Shadows P.subtypeₗᵢ U L σ) (d : Shadows P.subtypeₗᵢ V N σ) :
    ce L N ≤ 6*σ+2*ε := by
  obtain ⟨u,y⟩ := p.phase _ a small
  obtain ⟨K,s⟩ := p.scalar
  obtain ⟨v,h⟩ := p.base
  let A := scaleMatrix J u
  have t := ((op U-op (1:Rot E)).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [Submodule.norm_coe,h,mul_one] at t
  have r := slice_on_one (U:=U) s y h t
  have m : ‖A‖ ≤ 3 := by
    have w : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
    exact (norm_le_norm_sub_add A 1).trans ((add_le_add r w).trans (by linarith))
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have a₁ : ‖(L (N z) : E)-A (N z:E)‖ ≤ (σ+ε)*‖z‖ := by
    have l := c (N z)
    have j := y (N z)
    rw [N.norm_map] at l j
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U (N z:E)) _).trans
      (add_le_add ((norm_sub_rev _ _).le.trans l) j)
  have a₂ : ‖A (N z:E)-V (U (z:E))‖ ≤ (3*σ+ε)*‖z‖ := by
    have j : A (V (z:E)) = V (A (z:E)) :=
      congrArg (fun H : E →L[ℝ] E => H (z:E)) (scale_central (p.central _ b) u).eq
    rw [add_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A (V (z:E))) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,← map_sub]
      exact (A.le_opNorm _).trans (mul_le_mul m (d z) (norm_nonneg _) (by norm_num))
    rw [j,← map_sub,V.norm_map,norm_sub_rev]
    exact y z
  have a₃ := d.mul c z
  change ‖L (N z)-N (L z)‖ ≤ _
  rw [← P.subtypeₗᵢ.norm_map (_-_),map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V (U (z:E))) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (A (N z:E)) _).trans
      (add_le_add a₁ a₂)) a₃).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The complementary motion only has to be small for the first transfer. -/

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
theorem ce_near_unit (U V : Rot E) (h : ud U 1 ≤ δ) : ce U V ≤ δ+δ := by
  have i := ud.tri (U*V) V (V*U)
  have j : ud (U*V) V = ud U 1 := by simpa using ud.right V U 1
  have k : ud V (V*U) = ud U 1 := by simpa using (ud.left V 1 U).trans (ud.symm 1 U)
  rw [j,k] at i
  exact i.trans (add_le_add h h)

theorem MatchWord.gap (p : TerminalScalar D J P ε ρ) (sub : T ⊆ D)
    (a : MatchWord T P L X σ δ) (b : MatchWord T P L Y σ δ) (near : ud X 1 ≤ η)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (room : σ+η ≤ ρ) :
    ce X Y ≤ 6*σ+2*ε+(δ+δ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  have r := p.main_ce (sub u) (sub v) ((ud.tri U X 1).trans
    ((add_le_add x near).trans room)) lim e ep sp (lift_half a.left x) (lift_half b.left y)
  have z := ce_near_unit _ (actionAt Pᗮ Y) a.short
  have ja : Both P X (actionAt P X) (actionAt Pᗮ X) 0 :=
    ⟨half_shadow a.left,half_shadow a.right⟩
  have jb : Both P Y (actionAt P Y) (actionAt Pᗮ Y) 0 :=
    ⟨half_shadow b.left,half_shadow b.right⟩
  have w := (ja.mul jb).distance (jb.mul ja) (by norm_num) r z
  simpa only [ce,add_zero,mul_zero,zero_add] using w

variable [DecidableEq (Rot E)]

theorem outer_gap (p : TerminalScalar D J P ε ρ) (sub : T^k ⊆ D)
    (a : ∀ X ∈ S, MatchWord T P L X σ δ)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (room : k*σ+η ≤ ρ)
    (price : 6*(k*σ)+2*ε+(k*δ+k*δ) ≤ τ) :
    CentralGap S k η τ :=
  fun _ x h _ y => ((match_words a k _ x).gap p sub
    (match_words a k _ y) h (by positivity) ep lim e room).trans price

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The first transfer removes the complementary motion to exponential precision. -/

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

variable [DecidableEq (Rot E)] [Nontrivial E] {t : ℕ}
set_option exponentiation.threshold 90000000

theorem terminal_cross (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ relatives s g', MatchWord T P L X σ δ)
    (sub : T^(2^(t^8)+2^(t^8)) ⊆ D)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (fine : k+t^7 ≤ 2^(t^2))
    (room : (↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ+invPower n 5 ≤ ρ)
    (price : 6*((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ)+2*ε+
      ((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ+(↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ) ≤ ((2:ℝ)^(t^8))⁻¹)
    (small : δ ≤ 1/4) (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (g' i) (g' j)) :
    ∃ A, UDSeparated A (invPower n 5) ∧
      s.card ≤ A.card^(t^4)*2^(t^16*finrank ℝ E) ∧
      ∀ X ∈ A, MatchWord (T^(2^(t^8))) P L X ((↑(2^(t^8):ℕ):ℝ)*σ) ((2:ℝ)^k)⁻¹ := by
  have gap := outer_gap p sub a sp ep lim e room price
  obtain ⟨A,w,z,c⟩ := (half_action Pᗮ).transfer (b:=univ) (fun _ x => (a _ x).right) big lo hi
    dim le_rfl fine gap (fun _ x _ _ => (a _ x).short.trans small) ne rfl sep
  refine ⟨A,z,c,fun X x => ?_⟩
  obtain ⟨v,r⟩ := mem_filter.mp (w x)
  have q := match_words a _ X v
  exact ⟨q.left,q.right,q.lift,q.align,r () (mem_univ _)⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A logarithmic parameter gives sufficient precision on the first transfer. -/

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


def firstTurn (t : ℕ) : ℕ := 2^(t^8)
def bothTurns (t : ℕ) := firstTurn t + firstTurn t

theorem first_turn_le (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    bothTurns t ≤ 2^(u^2) := by
  have tp : 0 < t := by omega
  have f := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans lo
  have up := (Nat.le_self_pow (by decide) _).trans lo
  have j := Nat.mul_le_mul_right u (by omega : 2 ≤ u)
  rw [bothTurns,firstTurn,← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by rw [sq];omega)

theorem first_clock (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t) :
    t^4 ≤ u^17000000 ∧ u^17000000 ≤ (2^t)^13700000 ∧ u^509150+t^7 ≤ 2^(t^2) := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have ut := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
  have a := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 13700000)).trans lo
  have b := (Nat.le_self_pow (by decide : (13700000:ℕ) ≠ 0) _).trans lo
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13700000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _)),?_,?_⟩
  · refine (Nat.pow_le_pow_right up (by decide : 17000000 ≤ 2*13700000)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hi _
  have c := Nat.le_self_pow (by decide : (509150:ℕ) ≠ 0) u
  have d := Nat.mul_le_mul_right (u^509150) (show 2 ≤ u by omega)
  refine (show u^509150+t^7 ≤ u*u^509150 by omega).trans ?_
  rw [← pow_succ']
  refine (Nat.pow_le_pow_left ut _).trans ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem first_errors (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    (bothTurns t:ℝ)*termE u 509200+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    6*((bothTurns t:ℝ)*termE u 509200)+2*termE u 509240+
      ((bothTurns t:ℝ)*termE u 40+(bothTurns t:ℝ)*termE u 40) ≤ ((2:ℝ)^(t^8))⁻¹ ∧
    (firstTurn t:ℝ)*termE u 509200 ≤ termE u 509180 := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have f : (bothTurns t:ℝ) ≤ tower u 2 := by
    rw [← Summand.tower_nat]
    exact Nat.cast_le.mpr (first_turn_le big lo)
  have h : (bothTurns t:ℝ)*termE u 509200 ≤ termE u 509180 :=
    tower_fraction b (by decide) (by decide) f
  have a : (bothTurns t:ℝ)*termE u 40 ≤ termE u 4 :=
    tower_fraction b (by decide) (by decide) f
  have r := (terminal_radius b).2.2.2
  refine ⟨(add_le_add h le_rfl).trans r,?_,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right (firstTurn t) _)) (termE_pos _ _).le).trans h⟩
  have j : t^8 ≤ u^2 := ((Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 8 ≤ 13700000)).trans lo).trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ (wordEps_mono j)
  change _ ≤ termE u 2
  linarith only [a,h,termE_mono b (by decide : 4 ≤ 509180),
    termE_mono b (by decide : 4 ≤ 509240),
    termE_gain b (by decide : 2 < 4) (by decide),termE_pos u 4]

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The first pass cleans the complement at the required precision. -/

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

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

theorem terminal_pass [Nontrivial E]
    (p : TerminalScalar D J P (termE u 509240) (invPower u 72000000))
    (a : ∀ X ∈ relatives s g', MatchWord T P L X (termE u 509200) (termE u 40))
    (sub : T^(bothTurns t) ⊆ D)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001) (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) :
    ∃ A, UDSeparated A (invPower (u^17000000) 5) ∧
      s.card ≤ A.card^(t^4)*2^(t^16*finrank ℝ E) ∧
      ∀ X ∈ A, MatchWord (T^(firstTurn t)) P L X
        ((firstTurn t:ℝ)*termE u 509200) (termE u 509150) := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  obtain ⟨l,r,fine⟩ := first_clock big lo hi
  obtain ⟨room,price,_⟩ := first_errors big lo
  obtain ⟨e,lim,_,_,_,_,small⟩ := termE_small b
  exact terminal_cross p a sub (termE_pos _ _).le (termE_pos _ _).le lim e big l r
    (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) fine room price small ne sep

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Pay once for every transfer and both initial column records. -/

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


theorem front_le (big : 6000001 ≤ u) (grow : d*u^509220 ≤ w)
    (width : a^2 ≤ w) : frontPrice u a d ≤ u^42*w := by
  have up : 0 < u := by omega
  have dd := (Nat.le_mul_of_pos_right d (pow_pos up 509220)).trans grow
  have g := Nat.le_self_pow (by decide : (40:ℕ) ≠ 0) u
  have h := Nat.le_self_pow (by decide : (509220:ℕ) ≠ 0) u
  have p : (u^40+3)*(d+a^2) ≤ (2*u^40)*(2*w) := Nat.mul_le_mul (by omega) (by omega)
  have q : (u^509220+3)*d ≤ 2*w := by
    refine (Nat.mul_le_mul_right _ (show u^509220+3 ≤ 2*u^509220 by omega)).trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm (u^509220)]
    exact Nat.mul_le_mul_left _ grow
  have m := Nat.mul_le_mul_right w (Summand.step big
    (by decide : 40 < 42) (by decide : 6 ≤ 6000001))
  have f := Nat.le_mul_of_pos_left w (pow_pos up 40)
  unfold frontPrice
  rw [show (2*u^40)*(2*w)=4*(u^40*w) by ring] at p
  rw [Nat.mul_assoc] at m
  omega

theorem terminal_cost (big : 6000001 ≤ t) (lo : t^13700000 ≤ u)
    (grow : d*u^509220 ≤ w) (width : a^2 ≤ w)
    (first : l ≤ 2^(frontPrice u a d)*i)
    (second : i ≤ j^(t^4)*2^(t^16*d))
    (last : j < 2^(u^3*(u^3*w))) : l ≤ 2^(u^43*w) := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have up : 0 < u := by omega
  refine first.trans ((Nat.mul_le_mul_left _
    (second.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left last.le _)))).trans ?_)
  rw [← pow_mul,← pow_add,← pow_add]
  have tt := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 13700000)).trans lo
  have a₀ := Nat.mul_le_mul_left (u^3*(u^3*w)) tt
  rw [show u^3*(u^3*w)*u=u^7*w by ring] at a₀
  have t₁ := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 16 ≤ 13700000)).trans lo
  have b₀ : t^16*d ≤ w := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (t₁.trans (Nat.le_self_pow (by decide) _))).trans grow
  have p := front_le b grow width
  have h := Nat.mul_le_mul_right w (Nat.pow_le_pow_right up (by decide : 7 ≤ 42))
  have g := Nat.le_mul_of_pos_left w (pow_pos up 42)
  have k := Nat.mul_le_mul_right w (Summand.step b
    (by decide : 42 < 43) (by decide : 3 ≤ 6000001))
  rw [Nat.mul_assoc] at k
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Word-length accounting for the orbit pairs and all three transfers. -/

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


def lastHorizon (u : ℕ) := (2:ℕ)^(u^509162)

theorem terminal_lengths (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    bothTurns t ≤ lastHorizon u ∧
    firstTurn t * 2^(u^509086) + firstTurn t * 2^(u^509086) ≤ lastHorizon u := by
  have tp : 0 < t := by omega
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have up : 0 < u := by omega
  refine ⟨(first_turn_le big lo).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by decide))),?_⟩
  rw [firstTurn,← two_mul,← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have e := ((Nat.pow_le_pow_right tp (by decide : 8 ≤ 13700000)).trans lo).trans
    (Nat.le_self_pow (by decide : (509086:ℕ) ≠ 0) u)
  have p : 1 ≤ u^509086 := one_le_pow₀ (by omega)
  have j := Summand.step b (by decide : 509086 < 509162) (by decide : 3 ≤ 6000001)
  omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {T : Finset (Rot E)} {U V W : Rot E}

theorem terminal_range (one : 1 ∈ T) (sym : T⁻¹ = T)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) :
    T ⊆ T^(lastHorizon u) ∧ T^(bothTurns t) ⊆ T^(lastHorizon u) ∧
      (T^(firstTurn t))^(2^(u^509086)) ⊆ T^(lastHorizon u) ∧
      ∀ U ∈ (T^(firstTurn t))^(2^(u^509086)),
      ∀ V ∈ (T^(firstTurn t))^(2^(u^509086)), U⁻¹*V ∈ T^(lastHorizon u) := by
  obtain ⟨a,b'⟩ := terminal_lengths big lo
  rw [← pow_mul]
  refine ⟨?_,pow_subset_pow_right one a,pow_subset_pow_right one ((Nat.le_add_right _ _).trans b'),
    fun _ x _ y => pow_subset_pow_right one b' (sym_word_mul (sym_word_inv sym x) y)⟩
  simpa only [pow_one] using pow_subset_pow_right one (show 1 ≤ lastHorizon u by
    unfold lastHorizon;exact one_le_pow₀ (by decide))

theorem terminal_pair (one : 1 ∈ T) (sym : T⁻¹ = T) (u : U ∈ T) (v : V ∈ T)
    (w : W ∈ T) : U⁻¹*V ∈ T^8 ∧ (turn W U)⁻¹*turn W V ∈ T^8 := by
  have h (X : Rot E) (x : X ∈ T) : X ∈ T^1 := by simpa
  have r (X : Rot E) (x : X ∈ T) : turn W X ∈ T^3 :=
    sym_word_conj sym one (h X x) (h W w) le_rfl
  exact ⟨pow_subset_pow_right one (by decide : 1+1 ≤ 8)
    (sym_word_mul (sym_word_inv sym (h U u)) (h V v)),
    pow_subset_pow_right one (by decide : 3+3 ≤ 8)
      (sym_word_mul (sym_word_inv sym (r U u)) (r V v))⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A correction preserving also the unused spectral axes. -/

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
variable {c : Finset (Finset (Spectrum.Axis E))}

def tailAxes (Y : Rot E) (c : Finset (Finset (Spectrum.Axis E))) (_ : Unit) :
    Submodule ℝ E := axis (angleBasis Y) (univ \ c.biUnion id)

theorem tailAxes_rank (Y : Rot E) (i : Unit) :
    finrank ℝ (tailAxes Y c i) = (univ \ c.biUnion id).card := axis_rank _ _

theorem tailAxes_gap (f : Spectrum.Selection (angleValues Y) g m c) :
    Rotations.Separated (univ \ c.biUnion id) (angleValues Y) g := by
  intro i h j k
  have v : j ∈ c.biUnion id := by
    by_contra a
    exact k (Finset.mem_sdiff.mpr ⟨mem_univ _,a⟩)
  obtain ⟨s,u,b⟩ := mem_biUnion.mp v
  rw [abs_sub_comm]
  exact f.gaps _ u j b i (fun x => (Finset.mem_sdiff.mp h).2
    (mem_biUnion.mpr ⟨s,u,x⟩))

theorem allAxes_correction (f : Spectrum.Selection (angleValues Y) g m c)
    (pos : 0 < g) (near : ce Y U ≤ ε)
    (fit : dR E^2 * (g⁻¹ * ε) ≤ δ)
    (small : (c.card+1:ℝ)*(2*δ) ≤ 1/2) :
    ∃ V ∈ subspaceGroup (axesIn Y c), V ∈ subspaceGroup (tailAxes Y c) ∧
      ‖op U-op V‖ ≤ 4*(c.card+1:ℝ)*δ := by
  have h := cosine_comm_error near
  have nn : 0 ≤ ε := (ce.nonneg _ _).trans near
  let w := univ \ c.biUnion id
  let t := insert w c
  have p : 0 ≤ δ := (by unfold dR; positivity : 0 ≤ dR E^2*(g⁻¹*ε)).trans fit
  have l (s) (hs : s ∈ t) : commError (axis (angleBasis Y) s).starProjection U ≤ δ := by
    have r : Rotations.Separated s (angleValues Y) g := by
      rcases mem_insert.mp hs with rfl|a
      · exact tailAxes_gap f
      exact f.gaps _ a
    have b := (angle_diag Y).cut r pos h
    rw [Fintype.card_fin] at b
    exact b.trans fit
  have a : (t.card:ℝ) ≤ c.card+1 := by exact_mod_cast card_insert_le w c
  obtain ⟨V,v,z⟩ := summand_correction (R := axis (angleBasis Y))
    (fun _ _ _ _ => axes_commute _ _ _) l p
    ((mul_le_mul_of_nonneg_right a (by positivity)).trans small)
  exact ⟨V,fun i => acts_of_projection (z _ (mem_insert_of_mem i.property)),
    fun _ => acts_of_projection (z _ (mem_insert_self w c)),v.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) p)⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Adjusting the action on the plane preserves separation and gives a simultaneous lift. -/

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

variable {c : Finset (Finset (Spectrum.Axis P))}

theorem MatchWord.adjust (a : MatchWord T P L X ε δ)
    (f : Spectrum.Selection (angleValues L) g m c)
    (pos : 0 < g) (fit : dR P^2*(g⁻¹*ε) ≤ η) (small : (c.card+1:ℝ)*(2*η) ≤ 1/2)
    (ep : 0 ≤ ε) (dp : 0 ≤ δ)
    (cost : ε+δ+4*(c.card+1:ℝ)*η ≤ σ) :
    ∃ N ∈ subspaceGroup (axesIn L c), N ∈ subspaceGroup (tailAxes L c) ∧
      Both P X N 1 σ ∧ ∃ U ∈ T, Both P U N 1 σ := by
  obtain ⟨N,n,t,b⟩ := allAxes_correction f pos ((ce.symm _ _).le.trans a.align) fit small
  have price := (norm_nonneg _).trans b
  have h (U : Rot E) (z : ud U X ≤ ε) : Both P U N 1 σ := by
    have i := half_joint_close a.left a.right z a.short dp
    exact ⟨shadows_relax (shadows_update i.main b) cost,
      shadows_relax i.tail ((le_add_of_nonneg_right price).trans cost)⟩
  obtain ⟨U,u,q⟩ := a.lift
  exact ⟨N,n,t,h X (by simpa [ud] using ep),U,u,h U q⟩

variable [DecidableEq (Rot P)]

theorem adjusted_injective
    {i : Type} {s : Finset i} {A : i → Rot E} {F' : i → Rot P}
    (h : ∀ x ∈ s, Both P (A x) (F' x) 1 σ)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < ud (A x) (A y))
    (sp : 0 ≤ σ) (dp : 0 ≤ δ) (room : 4*σ+δ ≤ ε) :
    (s.image F').card = s.card ∧ UDSeparated (s.image F') δ := by
  have far (x) (a : x ∈ s) (y) (b : y ∈ s) (z : x ≠ y) : δ < ud (F' x) (F' y) := by
    by_contra! d
    exact (sep _ a _ b z).not_ge
      (((h _ a).distance (h _ b) sp d (le_refl _)).trans (by simpa [ud] using room))
  constructor
  · refine card_image_of_injOn (fun i a j b e => ?_)
    by_contra ne
    have t := far _ a _ b ne
    rw [e,ud,sub_self,norm_zero] at t
    exact t.not_ge dp
  intro X x Y y e
  obtain ⟨i,a,rfl⟩ := mem_image.mp x
  obtain ⟨j,b,rfl⟩ := mem_image.mp y
  exact far _ a _ b (fun t => e (congrArg _ t))

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Track the action and the negligible complementary action along the very same words. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ G₀ : Finset (Rot P)}

omit [FiniteDimensional ℝ E]

theorem both_inverses (one : 1 ∈ D) (sym : D⁻¹ = D) (nn : 0 ≤ ε)
    (a : ∀ X ∈ F₀, ∃ U ∈ D, Both P U X 1 ε) :
    ∀ X ∈ addInverses F₀, ∃ U ∈ D, Both P U X 1 ε := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,one,Both.one P nn⟩
  rcases mem_union.mp x with x|x
  · exact a _ x
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨U,u,z⟩ := a _ v
  exact ⟨U⁻¹,sym ▸ Finset.mem_inv.mpr ⟨U,u,rfl⟩,by simpa only [inv_one] using z.inv⟩

theorem both_words (a : ∀ X ∈ F₀, ∃ U ∈ D, Both P U X 1 ε)
    (k : ℕ) (X : Rot P) (x : X ∈ F₀^k) :
    ∃ U ∈ D^k, Both P U X 1 (k*ε) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,by rw [x];exact Both.one P (by simp)⟩
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    obtain ⟨U,u,h⟩ := ih Y y
    obtain ⟨V,v,g⟩ := a Z z
    refine ⟨U*V,by rw [pow_succ];exact mul_mem_mul u v,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    simpa only [mul_one] using h.mul g

theorem both_alphabet (one : 1 ∈ T) (sym : T⁻¹ = T) (nn : 0 ≤ ε)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 ε)
    (inside : T^k ⊆ D) (length : (k:ℝ)*ε ≤ σ) :
    ∀ X ∈ (addInverses F₀)^k, ∃ U ∈ D, Both P U X 1 σ := by
  intro X x
  obtain ⟨U,u,f⟩ := both_words (both_inverses one sym nn a) _ _ x
  exact ⟨U,inside u,f.mono length⟩

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Collect the corrected restrictions into a separated family. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

omit [DecidableEq (Rot E)] in
theorem adjusted_alphabet
    (a : ∀ X ∈ S, MatchWord T P L X ε δ) (sep : UDSeparated S θ)
    (f : Spectrum.Selection (angleValues L) g m c)
    (pos : 0 < g) (fit : dR P^2*(g⁻¹*ε) ≤ η) (small : (c.card+1:ℝ)*(2*η) ≤ 1/2)
    (ep : 0 ≤ ε) (dp : 0 ≤ δ)
    (cost : ε+δ+4*(c.card+1:ℝ)*η ≤ σ)
    (sp : 0 ≤ σ) (rp : 0 ≤ ρ) (room : 4*σ+ρ ≤ θ) :
    ∃ A : Finset (Rot P), A.card = S.card ∧ UDSeparated A ρ ∧
      (∀ X ∈ A, X ∈ subspaceGroup (axesIn L c)) ∧
      (∀ X ∈ A, X ∈ subspaceGroup (tailAxes L c)) ∧
      ∀ X ∈ A, ∃ U ∈ T, Both P U X 1 σ := by
  choose F' y z w r using fun X : S =>
    (a _ X.property).adjust f pos fit small ep dp cost
  have e := adjusted_injective (s:=univ) (A:=fun X : S => X.val) (F':=F')
    (fun X _ => w X) (fun X _ Y _ h => sep _ X.property _ Y.property
      (fun v => h (Subtype.ext v))) sp rp room
  rw [card_univ,Fintype.card_coe] at e
  refine ⟨univ.image F',e.1,e.2,?_,?_,?_⟩
  · intro X x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact y _
  · intro X x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact z _
  intro X x
  obtain ⟨i,_,rfl⟩ := mem_image.mp x
  exact r _

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Small restrictions on all spectral blocks imply a small transformation. -/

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
variable {c : Finset (Finset (Spectrum.Axis E))}

theorem terminal_columns (Y : Rot E) (p : 0 ≤ ε)
    (c : ∀ i, ‖A (angleBasis Y i)‖ ≤ ε) : ‖A‖ ≤ dR E * ε := by
  let b := angleBasis Y
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (dR_nonneg _) p)
  intro v
  have m (i) : ‖⟪b i,v⟫ • A (b i)‖ ≤ ε*‖v‖ := by
    rw [norm_smul,mul_comm]
    apply mul_le_mul (c i) _ (norm_nonneg _) p
    exact (norm_inner_le_norm (𝕜 := ℝ) (b i) v).trans_eq (by
      rw [b.orthonormal.norm_eq_one,one_mul])
  have e : (∑ i, ⟪b i,v⟫ • A (b i)) = A v := by
    simpa only [map_sum,map_smul] using congrArg A (b.sum_repr' v)
  rw [← e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => m i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rfl

theorem allAxes_close
    (h : U ∈ subspaceGroup (axesIn Y c))
    (k : U ∈ subspaceGroup (tailAxes Y c))
    (a : Motion (fun i => actionAt (axesIn Y c i)) univ U ε)
    (b : Motion (fun i => actionAt (tailAxes Y c i)) univ U ε)
    (p : 0 ≤ ε) : ud U 1 ≤ dR E * ε := by
  refine terminal_columns Y p fun i => ?_
  have t : ‖U (angleBasis Y i)-(1 : Rot E) (angleBasis Y i)‖ ≤ ε*‖angleBasis Y i‖ := by
    by_cases y : i ∈ c.biUnion id
    · obtain ⟨s,z,q⟩ := mem_biUnion.mp y
      have r := a ⟨s,z⟩ (mem_univ _)
      rw [← (actions_inside (axesIn Y c)).unit ⟨s,z⟩] at r
      exact action_column h (Subgroup.one_mem _) r
        (Submodule.subset_span ⟨⟨i,q⟩,rfl⟩)
    have r := b () (mem_univ _)
    rw [← (actions_inside (tailAxes Y c)).unit ()] at r
    exact action_column k (Subgroup.one_mem _) r
      (Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨mem_univ _,y⟩⟩,rfl⟩)
  rw [(angleBasis Y).orthonormal.norm_eq_one,mul_one] at t
  exact t

end Sketch
end BGT.Gap.Power.Rotations.Closing
end
