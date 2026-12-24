/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctLocalLadder
public import PowerGap.SuccinctLocalProbes
public import PowerGap.SuccinctPhaseAverage
public import PowerGap.SuccinctPowerSieve
public import PowerGap.SuccinctSmallInitial
public import PowerGap.SuccinctSquareCount
public import PowerGap.SuccinctTermCentral
public import PowerGap.SuccinctTermReject

/-! Projected words inherit the gap and the local packing estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

omit [DecidableEq (Rot E)] in
theorem TerminalScalar.restricted_gap
    (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ F₀^k, ∃ U ∈ D, Both P U X 1 σ)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (lim : ρ ≤ 1) (e : ε ≤ 1)
    (room : 4*σ+δ ≤ ρ) (margin : 6*σ+2*ε ≤ η) : CentralGap F₀ k δ η := by
  intro X x h Y y
  obtain ⟨U,u,b⟩ := a _ x
  obtain ⟨V,v,c⟩ := a _ y
  have f : ud U 1 ≤ ρ := by
    have z := b.distance (Both.one P sp) sp h (le_refl _)
    simpa [ud] using z.trans (by simpa [ud] using room)
  exact (p.main_ce u v f lim e ep sp b.main c.main).trans margin

omit [DecidableEq (Rot E)] in
theorem TerminalScalar.restricted_fine
    (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 σ)
    (pair : ∀ U ∈ T, ∀ V ∈ T, U⁻¹*V ∈ D)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (room : 4*σ+4*δ ≤ ρ) (margin : 2*σ+(2*ε+((2:ℝ)^l)⁻¹) ≤ η)
    (price : (l+3)*finrank ℝ E ≤ k) : FineCells F₀ η δ (2^k) := by
  intro A sub sep X x close
  choose R h w using fun Y : A => a _ (sub Y.property)
  obtain ⟨f,num,col⟩ := p.labels (s:=univ) (f:=R) (g₀:=fun Y : A => Y.val)
    (fun i _ j _ => pair _ (h i) _ (h j)) (fun i _ => (w i).main) ep sp l
  have inj : Set.InjOn f (univ : Finset A) := by
    intro Y hy Z hz e
    have d : ud Y.val Z.val ≤ 4*δ := by
      have z := ud.tri Y.val X Z.val
      rw [ud.symm X] at z
      linarith only [z,close _ Y.property,close _ Z.property]
    have i : ud (R Y) (R Z) ≤ ρ := by
      have v := (w Y).distance (w Z) sp d (le_refl _)
      exact v.trans (by simpa [ud] using room)
    by_contra ne
    exact (sep _ Y.property _ Z.property (fun t => ne (Subtype.ext t))).not_ge
      ((col Y hy Z hz e i).trans margin)
  rw [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num
  exact num.trans (Nat.pow_le_pow_right (by decide) price)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Count restricted letters by making two passes over the spectral blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {u₀ t w₀ : ℕ}
set_option exponentiation.threshold 120000000

set_option maxHeartbeats 800000 in
theorem terminal_end
    [Nontrivial P]
    (p : TerminalScalar D J P ε ρ)
    (one : 1 ∈ T) (sym : T⁻¹ = T)
    (words : T^(2^(u₀^479586)) ⊆ S) (inside : S ⊆ D)
    (pair : ∀ U ∈ S, ∀ V ∈ S, U⁻¹*V ∈ D)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 θ)
    (sub : ∀ X ∈ F₀, X ∈ subspaceGroup (axesIn L c))
    (sub' : ∀ X ∈ F₀, X ∈ subspaceGroup (tailAxes L c))
    (f : Spectrum.Selection (angleValues L) g m c)
    (sep : UDSeparated F₀ (invPower (u₀^18000000) 5))
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (dp : 0 ≤ θ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (time : (↑(2^(u₀^479586):ℕ):ℝ)*θ ≤ σ)
    (room : 4*σ+4*invPower (u₀^18000000) 5 ≤ ρ)
    (margin : 6*σ+2*ε ≤ wordEps (u₀^479568))
    (fit : 2*σ+(2*ε+((2:ℝ)^l)⁻¹) ≤ wordEps (101*u₀^479550))
    (price : (l+3)*finrank ℝ E ≤ w₀)
    (first : TermPayment u₀ w₀ (2*m) c.card)
    (second : TermPayment u₀ w₀ (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u₀) (hi : u₀^2 ≤ 2^t)
    (dim : finrank ℝ P ≤ u₀^3000001)
    (rich : u₀*u₀^3000001 ≤ w₀)
    (tiny : 2*dR P*wordEps (u₀^479592) ≤ invPower (u₀^18000000) 5) :
    F₀.card < 2^(u₀^3*(u₀^3*w₀)) := by
  have lift := both_alphabet one sym dp a words time
  have h : 0 ≤ invPower (u₀^18000000) 5 := by unfold invPower power;positivity
  have gap := p.restricted_gap (fun X x => by
    obtain ⟨U,y,z⟩ := lift X x
    exact ⟨U,inside y,z⟩) sp ep lim e
    (show 4*σ+invPower (u₀^18000000) 5 ≤ ρ by linarith only [h,room]) margin
    (F₀:=addInverses F₀) (k:=2^(u₀^479586))
  have pay := p.restricted_fine lift pair sp ep room fit price
  obtain ⟨x,y,z⟩ := addInverses_properties F₀
  exact lt_of_not_ge (fun many => terminal_reject first second f
    (addInverses_inside sub) (addInverses_inside sub') x y big lo hi dim
    gap pay z sep many rich tiny)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The two available precisions cover the spectral correction and the change of norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem terminal_adjust_room (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (blocks : b ≤ u^3000001) (lim : x ≤ termE u 479680) :
    (d:ℝ)^2*((invPower u 6000000)⁻¹*x) ≤ termE u 479640 ∧
    (b+1:ℝ)*(2*termE u 479640) ≤ 1/2 ∧
    x+termE u 479650+4*(b+1:ℝ)*termE u 479640 ≤ termE u 479630 := by
  have f : (d:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr dim
  have v : (b:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr blocks
  have z := power_one big 3000001
  have bd : (b+1:ℝ) ≤ 2*power u 3000001 := by linarith only [v,z]
  have w := terminal_inter big (by decide : 4 ≤ 479631)
    (by decide : 479631 < 479640) 3000001 (by decide)
  have w' : 4*((b:ℝ)+1)*termE u 479640 ≤ termE u 479631 :=
    (mul_le_mul_of_nonneg_right (by linarith only [bd,z] :
      4*((b:ℝ)+1) ≤ 100*power u 3000001) (termE_pos _ _).le).trans w
  refine ⟨?_,?_,?_⟩
  · rw [invPower,inv_inv,← mul_assoc]
    have r : (d:ℝ)^2*power u 6000000 ≤ 100*power u 12000002 := by
      have m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) f 2)
        (power_pos big 6000000).le
      rw [sq (power _ _),power_mul,power_mul] at m
      exact m.trans (le_mul_of_one_le_left (power_pos big _).le (by norm_num))
    refine (mul_le_mul_of_nonneg_left lim
      (mul_nonneg (sq_nonneg _) (power_pos big _).le)).trans ?_
    exact (mul_le_mul_of_nonneg_right r (termE_pos _ _).le).trans
      (terminal_inter big (by decide) (by decide) _ (by decide))
  · have a : termE u 479631 ≤ 1/80000 := Summand.unit big (by decide)
    linarith only [a,w']
  linarith only [w',lim,termE_pos u 479631,termE_mono big (by decide : 479631 ≤ 479680),
    termE_mono big (by decide : 479631 ≤ 479650),
    termE_gain big (by decide : 479630 < 479631) (by decide)]

theorem terminal_conjugates (big : 6000001 ≤ u) (p : 0 ≤ x) (dim : x ≤ power u 3000001) :
    √x*(2*fixedS u) ≤ invPower u 72000000 := by
  have h : fixedS u ≤ fixedR u := by
    change intermediate u (u^32) ≤ resolution u (u^32)
    rw [← inter_step]
    exact le_mul_of_one_le_left (dyadic_pos _ _).le (tower_one _ _)
  have w := (fixed_columns big p dim).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num))
    (sqrt_nonneg _)).trans (w.trans ?_)
  change termE u 25 ≤ invPower u 72000000
  linarith only [termE_pos u 25,termE_power big (by decide : 72000000 ≤ 120000000)
    (by decide : 4 ≤ 25)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Conclude the terminal bound after the complementary transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {u t w : ℕ}
set_option exponentiation.threshold 120000000

theorem terminal_finish [Nontrivial P]
    (p : TerminalScalar D J P (termE u 479740) (invPower u 72000000))
    (one : 1 ∈ T) (sym : T⁻¹ = T)
    (words : T^(2^(u^479586)) ⊆ S) (inside : S ⊆ D)
    (pair : ∀ U ∈ S, ∀ V ∈ S, U⁻¹*V ∈ D)
    (a : ∀ X ∈ C, MatchWord T P L X ε (termE u 479650))
    (ep : 0 ≤ ε) (cap : ε ≤ termE u 479680)
    (sep : UDSeparated C (invPower (u^17000000) 5))
    (f : Spectrum.Selection (angleValues L) (invPower u 6000000) m c)
    (price : finrank ℝ E*u^479611 ≤ w)
    (first : TermPayment u w (2*m) c.card)
    (second : TermPayment u w (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (rich : u*u^3000001 ≤ w) : C.card < 2^(u^3*(u^3*w)) := by
  classical
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have dim' := P.finrank_le.trans dim
  have pr : 0 ≤ invPower (u^18000000) 5 := by unfold invPower power;positivity
  obtain ⟨fit,small,cost⟩ := terminal_adjust_room b dim' first.1 cap
  obtain ⟨room,margin,_⟩ := terminal_radius b
  obtain ⟨A,y,z,h,l,v⟩ := adjusted_alphabet a sep f (invPower_pos b _) fit small
    ep (termE_pos _ _).le cost (termE_pos _ _).le pr margin
  obtain ⟨e,lim,_⟩ := termE_small b
  obtain ⟨time,q,i,j⟩ := end_tolls b (finrank ℝ E)
  rw [← y]
  exact terminal_end p one sym words inside pair v h l f z (termE_pos _ _).le
    (termE_pos _ _).le (termE_pos _ _).le lim e time room q i (j.trans price)
    first second big lo hi dim' rich (terminal_count b dim')

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A bound for one conjugacy cell under explicit spectral and payment conditions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {u t w : ℕ}
set_option exponentiation.threshold 120000000

set_option maxHeartbeats 1400000 in
theorem terminal_bundle [Nontrivial E] [Nontrivial P]
    (one : 1 ∈ T) (sym : T⁻¹ = T) (seed : W ∈ T)
    (p : TerminalScalar ((T^8)^(lastHorizon u)) J P (termE u 479740) (invPower u 72000000))
    (invariant : ∀ X ∈ T, commError P.starProjection X ≤ termE u 479740)
    (z : Shadows P.subtypeₗᵢ W L (4*termE u 479740))
    (f : Spectrum.Selection (angleValues L) (invPower u 6000000) m c)
    (first : TermPayment u w (2*m) c.card)
    (second : TermPayment u w (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001) (rich : u*u^3000001 ≤ w)
    (grow : finrank ℝ E*u^479720 ≤ w) (width : (finrank ℝ Pᗮ)^2 ≤ w)
    (sub : C ⊆ T) (h : Apart C (fixedR u))
    (y : ∀ V ∈ C, separation (turn W U) (turn W V) ≤ fixedS u) :
    C.card ≤ 2^(u^43*w) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl|ne
  · simp
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  let A : C → Rot E := fun X => X.val
  obtain ⟨_,_,tiny,_⟩ := termE_small b
  choose G left right corr using fun X : C =>
    terminal_correct (termE_pos _ _).le tiny (invariant X (sub X.property))
  have a : 1 ∈ T^8 := one_mem_pow one
  have i : (T^8)⁻¹ = T^8 := by rw [← inv_pow,sym]
  obtain ⟨inside,outer,inner,pair⟩ := terminal_range a i big lo
  have v (X Y : C) := terminal_pair one sym (sub X.property) (sub Y.property) seed
  have sep (X : C) (_ : X ∈ univ) (Y : C) (_ : Y ∈ univ) (e : X ≠ Y) :
      fixedR u < ud (A X) (A Y) :=
    (h _ X.property _ Y.property (fun t => e (Subtype.ext t))).trans_le (separation_le _ _)
  have tight (X : C) (_ : X ∈ univ) (Y : C) (_ : Y ∈ univ) :
      ud (turn W (A X)) (turn W (A Y)) ≤ invPower u 72000000 := by
    have q : separation (turn W (A X)) (turn W (A Y)) ≤ 2*fixedS u := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (point (turn W U)) _).trans
        (add_le_add ((separation_symm _ _).le.trans (y _ X.property)) (y _ Y.property))
    exact (op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left q (sqrt_nonneg _)).trans
        (terminal_conjugates b (dR_nonneg E) (Nat.cast_le.mpr dim)))
  have en : (univ : Finset C).Nonempty := by
    obtain ⟨X,x⟩ := ne
    exact ⟨⟨X,x⟩,mem_univ _⟩
  obtain ⟨s,r,j,g⟩ := terminal_front (f:=A) (g':=G) p b z
    (fun x _ y _ => (v x y).1) inside (fun x _ y _ => inside (v x y).2)
    (fun x _ => left x) (fun x _ => right x) (fun x _ => corr x) en sep tight
  obtain ⟨B,um,s₀,r₀⟩ := terminal_pass p g outer big lo hi dim r.2.1 j
  have price := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < u)
    (by decide : 479611 ≤ 479720))).trans grow
  have o : 1 ∈ (T^8)^(firstTurn t) := one_mem_pow a
  have k : ((T^8)^(firstTurn t))⁻¹ = (T^8)^(firstTurn t) := by rw [← inv_pow,i]
  have stop := terminal_finish p o k (Finset.Subset.refl _) inner pair r₀
    (mul_nonneg (Nat.cast_nonneg _) (termE_pos _ _).le) (first_errors big lo).2.2
    um f price first second big lo hi dim rich
  have done := terminal_cost big lo grow width r.2.2 s₀ stop
  rwa [card_univ,Fintype.card_coe] at done

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The full high-dimensional cell estimate using the light word and the common plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


omit [FiniteDimensional ℝ E] in
theorem term_sublength (one : 1 ∈ T) (u : ℕ) : T ⊆ (T^8)^(lastHorizon u) := by
  rw [← pow_mul]
  have g : 1 ≤ 8*lastHorizon u := by change 0 < 8*lastHorizon u;unfold lastHorizon;positivity
  simpa only [pow_one] using pow_subset_pow_right one g

set_option maxHeartbeats 800000 in
theorem terminal_cell [Nontrivial E]
    (p : TerminalSize u (finrank ℝ E) e h)
    (pilot : FastPilot u) (base : divisorBase ≤ u)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (seed : W ∈ T)
    (light : Disc.AtLevel u 480000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (T^8)^(lastHorizon u), J*op Y = op Y*J)
    (pl : ScalarPlane ((T^8)^(lastHorizon u)) (termSmall ((T^8)^(lastHorizon u)) u)
      J P r (termE u 479740))
    (small : r ≤ u^h)
    (sub : C ⊆ T) (a : Apart C (fixedR u))
    (y : ∀ V ∈ C, separation (turn W U) (turn W V) ≤ fixedS u) :
    C.card ≤ 2^(finrank ℝ E*u^2120999) := by
  classical
  have b := p.big
  have bound := pl.codim.trans (Nat.mul_le_mul_left 160 small)
  obtain ⟨rich,grow,width,low⟩ := p.prices bound
  have z := P.finrank_add_finrank_orthogonal
  let : Nontrivial P := finrank_pos_iff.mp (by omega : 0 < finrank ℝ P)
  have v := pl.terminal s centr low
  have a' : ∀ X ∈ T, commError P.starProjection X ≤ termE u 479740 :=
    fun _ x => pl.invariant _ (term_sublength one u x)
  have e := (termE_small b).2.2.1
  have q := termE_pos u 479740
  obtain ⟨L,l⟩ := plane_polar (a' _ seed) (by linarith only [e])
  have m := shadows_relax l (show 2*termE u 479740 ≤ 4*termE u 479740 by linarith only [q])
  obtain ⟨c,f,x,h⟩ := p.choose m light (a' _ seed) (by linarith only [e]) pilot
  obtain ⟨t,bt,lo,hi⟩ := terminal_log (divisorBase_log.trans base) primeCutoff_large
  have d := terminal_bundle one sym seed v a' m f x h bt lo hi p.dim rich grow width sub a y
  refine d.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [Nat.mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Room for a polynomial threshold and exponentially precise comparisons. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_tower {x y : ℝ} {k f g : ℕ} (big : 6000001 ≤ t)
    (a : x ≤ tower t 12) (b : y ≤ tower t 12) (p : 0 ≤ y)
    (lo : 14 ≤ f) (hi : f+2 ≤ g) (u : k ≤ t) :
    x * (tower t g)⁻¹ * y ≤ ((tower t f)⁻¹)^k := by
  rw [mul_right_comm,← div_eq_mul_inv,inv_pow,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact tower_times big (tower_times big a b (by decide : 12 < 13) (by decide) p)
    (tower_raise big (show f < f+1 by omega) u) (by omega) (by omega)
    (pow_nonneg (tower_pos _ _).le _)

theorem slice_poly (big : 6000001 ≤ t) :
    power t 18000000 ≤ tower t 6 := by
  rw [show 18000000 = 9000000+9000000 by decide,← power_mul]
  have e : power t 9000000 ≤ tower t 4 := polynomial_le_tower big (by decide) 4 (by decide)
  exact tower_times big e e (by decide) (by decide) (power_pos big _).le

theorem slice_dimension (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    4*(d:ℝ) ≤ (power t 18000000)^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ power t 3000001
    from Nat.cast_le.mpr dim) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [sq,power_mul]
  exact power_gain big (by decide) (by norm_num)

theorem slice_uncertainty (big : 6000001 ≤ t) {x : ℝ} (p : 0 ≤ x)
    (dim : x ≤ tower t 6) :
    8*x^6*(tower t 480810)⁻¹*(power t 18000000)^2 ≤ ((tower t 480710)⁻¹)^4 ∧
    x^8*(tower t 480810)⁻¹*(power t 18000000)^4 ≤ ((tower t 480710)⁻¹)^4 ∧
    2*(tower t 480910)⁻¹*(power t 18000000)^2 ≤ ((tower t 480710)⁻¹)^2 := by
  have a : 8*x^6 ≤ tower t 12 := tower_times big (tower_up big 6 (by decide) (by norm_num))
    (tower_steps big dim (by decide : 6 < 8) (by omega) p) (by decide) (by decide)
    (pow_nonneg p _)
  have b := slice_poly big
  have c := (power_pos big 18000000).le
  refine ⟨slice_tower big a (tower_steps big b (by decide) (by omega) c)
    (pow_nonneg c _) (by decide) (by decide) (by omega), ?_, ?_⟩
  · exact slice_tower big (tower_steps big dim (by decide) (by omega) p)
      (tower_steps big b (by decide) (by omega) c) (pow_nonneg c _)
      (by decide) (by decide) (by omega)
  exact slice_tower big (tower_up big _ (by decide) (by norm_num))
    (tower_steps big b (by decide) (by omega) c) (pow_nonneg c _)
    (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Maps from the real span of the scalar units are determined isometrically on one unit vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

def LineScalar (J K M : E →L[ℝ] E) : Prop :=
  ∃ a b c d : ℝ, M = (a • (1:E →L[ℝ] E) + b • J) + c • K + d • (J*K)

omit [FiniteDimensional ℝ E] in
theorem line_scalar (s : y ∈ fieldLine J K x) :
    ∃ M, LineScalar J K M ∧ M x = y := by
  obtain ⟨u,i,v,j,rfl⟩ := mem_sup.mp s
  obtain ⟨p,l,q,f,rfl⟩ := mem_sup.mp i
  obtain ⟨m,t,n,g,rfl⟩ := mem_sup.mp j
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp l
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp f
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp g
  refine ⟨_,⟨a,b,c,d,rfl⟩,?_⟩
  simp only [add_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,add_assoc]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.mem (s : LineScalar J K M) (x : E) : M x ∈ fieldLine J K x := by
  obtain ⟨a,b,c,d,rfl⟩ := s
  let L := fieldLine J K x
  obtain ⟨p,q,r,t⟩ := (fieldLine_le (P := L) (J := J) (K := K) (x := x)).mp le_rfl
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem a p) (L.smul_mem b q))
    (L.smul_mem c r)) (L.smul_mem d t)

omit [FiniteDimensional ℝ E] in
theorem LineScalar.sub (s : LineScalar J K A) (t : LineScalar J K B) :
    LineScalar J K (A-B) := by
  obtain ⟨a,b,c,d,rfl⟩ := s
  obtain ⟨e,f,g,h,rfl⟩ := t
  refine ⟨a-e,b-f,c-g,d-h,?_⟩
  simp only [sub_smul]
  abel

theorem LineScalar.norm_at (s : ScalarList J K) (t : LineScalar J K M) (u : ‖x‖ = 1) :
    ‖M‖ ≤ ‖M x‖ := by
  have r : Scaled M := by
    obtain ⟨a,b,c,d,rfl⟩ := t
    exact ScalarList.scaled s a b c d
  obtain ⟨a,p,e⟩ := r
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p,
    ← real_inner_self_eq_norm_sq,← M.adjoint_inner_left,← mul_apply_eq_comp,
    e,smul_apply,one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq,
    u,one_pow,mul_one]
  exact mul_le_of_le_one_right p (opNorm_le_bound _ zero_le_one fun v => by simp)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Fit a scalar separately on each direction, then compare across perpendicular lines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

theorem GoodColumns.at_unit (g : GoodColumns J K Q M w) (f : fieldLine J K x ≤ Qᗮ)
    (u : ‖x‖ = 1) : ∃ A, LineScalar J K A ∧ A x = (fieldLine J K x).starProjection (M x)
      ∧ ‖(M-A) x‖ ≤ w := by
  obtain ⟨A,a,l⟩ := line_scalar ((fieldLine J K x).starProjection_apply_mem (M x))
  refine ⟨A,a,l,?_⟩
  have i := g x f u
  rwa [offLine,starProjection_orthogonal_val,← l,← sub_apply] at i

theorem GoodColumns.fit (g : GoodColumns J K Q M w) (f : fieldLine J K x ≤ Qᗮ) :
    ∃ A, LineScalar J K A ∧ ‖(M-A) x‖ ≤ w*‖x‖ := by
  by_cases z : x = 0
  · refine ⟨_,⟨0,0,0,0,rfl⟩,?_⟩
    simp [z]
  have p := norm_pos_iff.mpr z
  have r : fieldLine J K (‖x‖⁻¹ • x) ≤ Qᗮ := by
    obtain ⟨a,b,c,d⟩ := fieldLine_le.mp f
    rw [fieldLine_le,map_smul,map_smul,map_smul]
    exact ⟨Qᗮ.smul_mem _ a,Qᗮ.smul_mem _ b,Qᗮ.smul_mem _ c,Qᗮ.smul_mem _ d⟩
  obtain ⟨A,a,_,l⟩ := g.at_unit r (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  refine ⟨A,a,?_⟩
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    div_le_iff₀ p] at l
  exact l

theorem LineScalar.project (b : LineScalar J K B)
    (e : A x = (fieldLine J K x).starProjection (M x))
    (f : C y = (fieldLine J K y).starProjection (M y))
    (perp : fieldLine J K y ≤ (fieldLine J K x)ᗮ)
    (err : ‖(M-B) (x-y)‖ ≤ r) (other : ‖(M-C) y‖ ≤ w) : ‖(A-B) x‖ ≤ r+w := by
  let L := fieldLine J K x
  have q := (L.norm_starProjection_apply_le _).trans err
  have t := (L.norm_starProjection_apply_le _).trans other
  have i := (norm_add_le _ _).trans (add_le_add q t)
  have c : L.starProjection (C y) = 0 :=
    by rw [starProjection_apply_eq_zero_iff,f]; exact perp (starProjection_apply_mem _ _)
  have u : L.starProjection (B y) = 0 := by
    rw [starProjection_apply_eq_zero_iff]; exact perp (b.mem y)
  have v : L.starProjection (B x) = B x := starProjection_eq_self_iff.mpr (b.mem x)
  change A x = L.starProjection (M x) at e
  rw [map_sub (M-B),map_sub,sub_apply,sub_apply,sub_apply,map_sub,map_sub,map_sub,
    u,c,v,← e,sub_zero,sub_add_cancel] at i
  exact i

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Scalar fits at arbitrary good unit vectors differ by at most twelve times the column error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

theorem GoodColumns.compare (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (f : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (h : fieldLine J K y ≤ Qᗮ) (v : ‖y‖ = 1)
    (a : LineScalar J K A) (e : A x = (fieldLine J K x).starProjection (M x))
    (b : LineScalar J K B) (l : B y = (fieldLine J K y).starProjection (M y))
    (perp : fieldLine J K y ≤ (fieldLine J K x)ᗮ) : ‖A-B‖ ≤ 6*w := by
  obtain ⟨D,d,i⟩ := g.fit (field_sub f h)
  have k := (norm_sub_le x y).trans_eq (by rw [u,v,one_add_one_eq_two])
  have m := i.trans (mul_le_mul_of_nonneg_left k p)
  have n : ‖(M-D) (y-x)‖ ≤ w*2 := by rw [← neg_sub x y,map_neg,norm_neg]; exact m
  have e₁ : ‖(M-A) x‖ ≤ w := by
    have t := g x f u
    rwa [offLine,starProjection_orthogonal_val,← e,← sub_apply] at t
  have e₂ : ‖(M-B) y‖ ≤ w := by
    have t := g y h v
    rwa [offLine,starProjection_orthogonal_val,← l,← sub_apply] at t
  have r := (LineScalar.norm_at s (a.sub d) u).trans (d.project e l perp m e₂)
  have t := (LineScalar.norm_at s (b.sub d) v).trans (d.project l e (perp_symmetry perp) n e₁)
  have i := norm_sub_le_norm_sub_add_norm_sub A D B
  rw [norm_sub_rev D B] at i
  exact i.trans ((add_le_add r t).trans_eq (by ring))

theorem GoodColumns.across (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E)
    (f : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (h : fieldLine J K y ≤ Qᗮ) (v : ‖y‖ = 1)
    (a : LineScalar J K A) (e : A x = (fieldLine J K x).starProjection (M x))
    (b : LineScalar J K B) (l : B y = (fieldLine J K y).starProjection (M y)) :
    ‖A-B‖ ≤ 12*w := by
  let F := forbidden J K Q
  let L := fieldLine J K x ⊔ fieldLine J K y
  have r := (add_rank_bound F L).trans (Nat.add_le_add (forbidden_rank J K Q)
    ((add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le J K x) (line_rank_le J K y))))
  obtain ⟨z,c,n⟩ := perp_unit (r.trans_lt dim)
  have t := field_free s (orthogonal_le (show F ≤ F ⊔ L from le_sup_left) c)
  have i := orthogonal_le (show L ≤ F ⊔ L from le_sup_right) c
  obtain ⟨C,d,j,_⟩ := g.at_unit t n
  have r₁ := g.compare s p f u t n a e d j (field_orthogonal s
    (orthogonal_le (show fieldLine J K x ≤ L from le_sup_left) i))
  have r₂ := g.compare s p h v t n b l d j (field_orthogonal s
    (orthogonal_le (show fieldLine J K y ≤ L from le_sup_right) i))
  rw [norm_sub_rev] at r₂
  exact (norm_sub_le_norm_sub_add_norm_sub A C B).trans ((add_le_add r₁ r₂).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One scalar works on the complement of the whole forbidden subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

def SliceNorm (P : Submodule ℝ E) (M : E →L[ℝ] E) (w : ℝ) : Prop :=
  ∀ x ∈ P, ‖M x‖ ≤ w*‖x‖

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.of_unit (f : ∀ x ∈ P, ‖x‖ = 1 → ‖M x‖ ≤ w) :
    SliceNorm P M w := by
  intro x g
  by_cases z : x = 0
  · simp [z]
  have p := norm_pos_iff.mpr z
  have l := f _ (P.smul_mem ‖x‖⁻¹ g) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  rwa [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    div_le_iff₀ p] at l

theorem field_in_slice (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) :
    x ∈ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry f
  have a (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal s (u hy))
  have v : forbidden J K Q ≤ (fieldLine J K x)ᗮ := by
    refine sup_le (sup_le u ?_) (sup_le ?_ ?_)
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.2
  exact perp_symmetry v (fieldLine_self _ _ _)

theorem GoodColumns.scalar (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) :
    ∃ A, LineScalar J K A ∧ ‖A‖ ≤ ‖M‖ ∧ SliceNorm (forbidden J K Q)ᗮ (M-A) (13*w) := by
  obtain ⟨x,f,u⟩ := perp_unit ((forbidden_rank J K Q).trans_lt (by omega))
  obtain ⟨A,a,e,_⟩ := g.at_unit (field_free s f) u
  refine ⟨A,a,(a.norm_at s u).trans ?_,SliceNorm.of_unit ?_⟩
  · rw [e]
    exact ((fieldLine J K x).norm_starProjection_apply_le _).trans
      ((M.le_opNorm _).trans_eq (by rw [u,mul_one]))
  intro y m n
  obtain ⟨B,b,l,i⟩ := g.at_unit (field_free s m) n
  have k := g.across s p dim (field_free s f) u (field_free s m) n a e b l
  rw [norm_sub_rev] at k
  have t := (B-A).le_opNorm y
  rw [n,mul_one] at t
  rw [← sub_add_sub_cancel M B A,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add i (t.trans k)).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Norm bounds restricted to a subspace, including passage to the adjoint of a normal operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.mono (f : SliceNorm P A r) (k : r ≤ w) : SliceNorm P A w :=
  fun x a => (f x a).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.bound (P : Submodule ℝ E) (k : ‖A‖ ≤ r) : SliceNorm P A r :=
  fun x _ => (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.unit (f : SliceNorm P A r) (m : x ∈ P) (n : ‖x‖ = 1) :
    ‖A x‖ ≤ r := (f _ m).trans_eq (by rw [n,mul_one])

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.add (f : SliceNorm P A r) (g : SliceNorm P B w) :
    SliceNorm P (A+B) (r+w) := by
  intro x m
  rw [add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f x m) (g x m))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.sub (f : SliceNorm P A r) (g : SliceNorm P B w) :
    SliceNorm P (A-B) (r+w) := by
  intro x m
  rw [sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f x m) (g x m))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.mul (f : SliceNorm P A r) (k : ‖B‖ ≤ w) : SliceNorm P (B*A) (w*r) := by
  intro x m
  rw [mul_apply_eq_comp,mul_assoc]
  exact (B.le_opNorm _).trans (mul_le_mul k (f x m) (norm_nonneg _) ((norm_nonneg _).trans k))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.on_right (f : SliceNorm P A r) (k : ‖B‖ ≤ w)
    (p : 0 ≤ r) (g : ∀ x ∈ P, B x ∈ P) : SliceNorm P (A*B) (r*w) := by
  intro x m
  rw [mul_apply_eq_comp,mul_assoc]
  exact (f _ (g x m)).trans (mul_le_mul_of_nonneg_left
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))) p)

theorem SliceNorm.flip (f : SliceNorm P A r) (n : adjoint A*A = A*adjoint A) :
    SliceNorm P (adjoint A) r := by
  intro x m
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (f x m)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← adjoint_inner_left,← adjoint_inner_left,adjoint_adjoint]
  change ⟪(A*adjoint A) x,x⟫ ≤ ⟪(adjoint A*A) x,x⟫
  rw [n]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
