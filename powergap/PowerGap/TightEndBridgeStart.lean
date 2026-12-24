/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndJointCluster
public import PowerGap.TightEndKernelLoss
public import PowerGap.TightEndOpeningOrbit
public import PowerGap.TightEndScoreOdds
public import PowerGap.TightEndSparseProjection

/-! Successive preliminary intervals with enough word length between them to test and rebalance a relative word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t q j : ℕ}

def nextOpening (t n : ℕ) := n+2*t^490501

theorem middle_room {n : ℕ} (big : 6000001 ≤ t) (q : ℕ) (step : j < n+t^490501) :
    6*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^490501 := Nat.pow_le_pow_right (by omega) (by decide)
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem first_short {n : ℕ} (q : ℕ) (step : j < n+t^490501)
    (fit : n+t^490501 ≤ t^490502) :
    6*orbitLength t q j ≤ 2*orbitLength t q (t^490502) := by
  have r := length_mono t q (show j+1 ≤ t^490502 by omega)
  rw [orbit_succ] at r
  omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Test the terminal mesh itself. Either it yields a better opening or its tensor screen pays the telescope. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.TightEnd.Sketch.Spectrum

theorem terminal_trace_budget (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (T : Finset (Rot E)) (safe : SafeFamily t D J T id)
    (thin : ThinFamily T id J)
    (hlo : 3 ≤ k) (hhi : k ≤ 2110000) (fit : 2+(k+489363+19) ≤ j)
    (cap : j+5 ≤ 493360+k) (lim : j ≤ min (e+1) 3000001) (top : i+2 ≤ 452516)
    (ang : min (e+1) 3000001 < j+(i+i))
    (bad : ∀ x ∈ T, ∀ y ∈ T, invPower t (i+2) ≤ |tau (op (x⁻¹*y))| → ¬ RawOpening t J (x⁻¹*y)) :
    T.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 3000001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^489461 from Nat.pow_le_pow_right (by omega) (by decide))
    hlo hhi
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 493360)
    (by decide : 493360 < 493361)
  have deg := degree_price big (show openingPowers t ≤ t^489363 from le_rfl) (finrank ℝ E) k
  have decay : (tower t 493360)⁻¹^(finrank ℝ E*t^k) ≤
      invPower t (i+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at (a := k) big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T id safe thin (fun x => point x)
    (fun x _ => point_unit _) scale.max size
    fit lim (min_le_right _ _) ang
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op (x⁻¹*y))| ≤ invPower t (i+2)
  · exact Or.inl low
  have large : openingTrace t ≤ |tau (op (x⁻¹*y))| :=
    (invPower_mono big top).trans (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (safe x hx y hy) big b large).resolve_left
    (bad x hx y hy (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large terminal mesh permits a shorter trace exponent directly, before the Ramsey step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

theorem terminal_room (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n+t^490501) :
    2*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^490501 := Nat.pow_le_pow_right (by omega) (by decide)
  have a₀ : 0 < t^490501 := pow_pos (by omega) _
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem Ready.retry (p : Ready big i h S R J K)
    (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^490502)
    (x : U ∈ (relatives S R)^orbitLength t q (n+t^490501))
    (y : V ∈ (relatives S R)^orbitLength t q (n+t^490501))
    (lo : openIndex e+2 < v) (hi : v ≤ 452516)
    (trace : invPower t (v-3+2) ≤ |tau (op (U⁻¹*V))|)
    (raw : RawOpening t J (U⁻¹*V)) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W := by
  let := Ready.nontrivial p
  have mem : U⁻¹*V ∈ (relatives S R)^(2*orbitLength t q (n+t^490501)) := by
    rw [two_mul,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) x) y
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) mem
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (terminal_room big q le_rfl)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ v-3+2) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,by omega,g⟩

theorem terminal_trace_parameters {e v : ℕ} (low : 1003 ≤ v) (hi : v ≤ 452516)
    (top : e ≤ 3000001) (sharp : 2*v+2094999 ≤ e+34) (small : e ≤ 2528000+2*v) :
    let j := e-2*v+40
    let k := j+2000-493000
    3 ≤ k ∧ k ≤ 2110000 ∧ 2+(k+489363+19) ≤ j ∧ j+5 ≤ 493360+k ∧
    j ≤ min (e+1) 3000001 ∧ v-3+2 ≤ 452516 ∧ min (e+1) 3000001 < j+(v-3+(v-3)) := by
  dsimp only
  omega

theorem Ready.terminal_screen (p : Ready big i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^490502)
    (lo : openIndex e+2 < v) (hi : v ≤ 452516) (sharp : 2*v+2094999 ≤ e+34)
    (small : e ≤ 2528000+2*v)
    (bad : ¬ ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W)
    (mesh : Mesh J ((relatives S R)^orbitLength t q (n+t^490501)) a) :
    a.card ≤ 2^(finrank ℝ E*t^(e-2*v+40+4)) := by
  let := Ready.nontrivial p
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have idx := openIndex_range e
  have top := scale.hi
  have jle : n+t^490501 ≤ t^490502 := by unfold nextOpening at fit; omega
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun _ x _ y => Ready.safe_orbit p jle (mesh.subset x) (mesh.subset y)
  have thin : ThinFamily a id J := by
    intro U x V y ne
    exact none.small ((safe U x V y).mem (by unfold openingPowers; exact pow_pos (by omega) _)
      (arcLength_pos t)) (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (mesh.low U x V y ne)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := terminal_trace_parameters (by omega : 1003 ≤ v) hi top sharp small
  refine terminal_trace_budget (j:=e-2*v+40) (i:=v-3) (k:=e-2*v+40+2000-493000)
    big g p.units none a safe thin h₁ h₂ h₃ h₄ h₅ h₆ h₇ ?_
  intro U x V y trace raw
  exact bad (Ready.retry p g none fit (mesh.subset x) (mesh.subset y) lo hi trace raw)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Run one preliminary interval with a chosen mean exponent and length offset. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

def windowPrice (χ v : ℕ) := χ+2094599-2*v

theorem Design.preliminary {χ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (w : W ∈ (relatives S R)^orbitLength t q n)
    (lo : openIndex e+2 ≤ v) (sharp : 2*v+2094999 ≤ e+34) (start : OpeningWord t v J W)
    (fit : n+t^490501 ≤ t^490502)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 461500 ≤ χ) (capχ : χ ≤ v)
    (fee : ∀ a : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (n+t^490501)) a →
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v-1)*t^490501)) :
    ∃ j < n+t^490501, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      (∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50) ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(windowPrice χ v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  have top := start.hi
  have room := fit.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 490502 ≤ 493650))
  have span : gapSpan t q (n+t^490501) ≤ openingSpan t q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (length_mono _ _ fit))
  obtain ⟨j,zj,step,a,c,g,f,hi⟩ := d.telescope_mesh p scale
    (by unfold windowPrice; omega) n fee
    (Early.subset none (pow_subset_pow_right (Ready.has_one p) span))
  have l := step.trans_le fit
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z : W ∈ (relatives S R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) (length_mono t q zj) w
  have y : a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v))*b.card := by
    obtain ⟨fund,par⟩ := early_payment (pilot_scale p.scale) (range_two_law p.scale) big scale p.dim lo top sharp floor enough capχ
    have edge := opening_edge e
    exact Ready.high_gap p fund par (window_edge scale (by omega) edge)
      l.le none z (balanced_allowance (by omega : 3 ≤ t) start.squares) g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,step,b,c,⟨step.trans_le room,?_,n.apart,f,fun _ => ne⟩,n.low,?_,?_⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    have v : 0 < orbitLength t q j := by unfold orbitLength; positivity
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) z (g.subset hU))
  · rw [two_mul,pow_add,mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _ y)
  have eq : tau (rotMean b) = tau (op W) := by
    rw [← mean_trace]
    exact (expect_congr rfl trace).trans (expect_const ne _)
  rw [eq]
  exact start.trace

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A finite Ramsey bound using a maximal set of mutually large inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {I : Type} {s : Finset I} {H : I → I → ℝ} {a : ℝ} {R m : ℕ}

theorem find_neighbors (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : R*m < s.card) :
    ∃ x ∈ s, ∃ v ⊆ s, m ≤ v.card ∧ x ∉ v ∧ ∀ y ∈ v, H x y ≤ a := by
  let F (x y : I) : ℝ := if x = y then -a else -H x y
  have r (x y : I) : F x y = F y x := by
    by_cases eq : x = y
    · rw [eq]
    simp only [F,ite_eq_right eq,ite_eq_right (Ne.symm eq),sym x y]
  obtain ⟨b,sub,far,cov⟩ := score_net s F (-a) r (by intro x _; simp [F])
  have cap : b.card ≤ R := by
    apply bound _ sub
    intro x hx y hy ne
    simpa only [F,ite_eq_right ne,neg_lt_neg_iff] using far x hx y hy ne
  let A (x : I) := s.filter fun y => x ≠ y ∧ H x y ≤ a
  have k : ∃ x ∈ b, m ≤ (A x).card := by
    by_contra! bad
    have u : s ⊆ b.biUnion (fun x => insert x (A x)) := by
      intro y hy
      obtain ⟨x,hx,g⟩ := cov y hy
      refine mem_biUnion.mpr ⟨x,hx,mem_insert.mpr ?_⟩
      by_cases ne : x = y
      · exact Or.inl ne.symm
      exact Or.inr (mem_filter.mpr ⟨hy,ne,by simpa only [F,ite_eq_right ne,neg_le_neg_iff] using g⟩)
    apply large.not_ge
    refine (card_le_card u).trans (card_biUnion_le.trans ?_)
    have z := sum_le_sum (s := b)
      (f := fun x => (insert x (A x)).card) (g := fun _ => m) (fun x hx =>
        (card_insert_le _ _).trans (bad x hx))
    rw [sum_const,smul_eq_mul] at z
    exact z.trans (Nat.mul_le_mul_right _ cap)
  obtain ⟨x,hx,hi⟩ := k
  exact ⟨x,sub hx,A x,filter_subset _ _,hi,fun z => (mem_filter.mp z).2.1 rfl,
    fun y hy => (mem_filter.mp hy).2.2⟩

theorem ramsey_small (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : (R+1)^m ≤ s.card) :
    ∃ u ⊆ s, u.card = m ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → H x y ≤ a := by
  induction m generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [pow_succ',add_mul,one_mul] at large
    have q : R*(R+1)^m < s.card := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) large
    obtain ⟨x,hx,v,hv,hg,miss,ok⟩ := find_neighbors sym bound q
    obtain ⟨u,hu,eq,sep⟩ := ih (s := v) (fun b hb => bound b (hb.trans hv)) hg
    refine ⟨insert x u,insert_subset hx (hu.trans hv),?_,?_⟩
    · rw [card_insert_of_notMem (fun e => miss (hu e)),eq]
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
    · exact (ne rfl).elim
    · exact ok _ (hu k)
    · rw [sym]; exact ok _ (hu h)
    exact sep _ h _ k ne

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large mean forces a large family with *all* distinct inner products positive at the mean-square scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct InnerProductSpace
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset I} {x : I → E} {v : E} {R N : ℕ}

theorem projection_limit (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (proj : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (low : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫ ≤ ‖v‖^2/8) :
    ‖v‖^2 * s.card ≤ 8 := by
  have lower := projected_mean x (fun _ => (1:ℝ)) v s proj
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at lower
  have upper (i : I) (hi : i ∈ s) :
      ∑ j ∈ s, ⟪x i,x j⟫ ≤ (s.card:ℝ)*(‖v‖^2/8)+1 := by
    have b := sum_le_sum (s := s) (f := fun j => ⟪x i,x j⟫)
      (g := fun j => ‖v‖^2/8 + if i = j then 1 else 0) (by
        intro j hj
        split_ifs with h
        · subst j
          rw [real_inner_self_eq_norm_sq,unit i hi,one_pow]
          exact le_add_of_nonneg_left (by positivity)
        rw [add_zero]
        exact low i hi j hj h)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi] using b
  have h := lower.trans (sum_le_sum upper)
  rw [sum_const,nsmul_eq_mul] at h
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.card_pos : 0 < (s.card:ℝ))
  linarith only [h]

theorem rich_clique (ne : s.Nonempty) (pos : 0 < N)
    (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : 8*(N:ℝ)⁻¹ < ‖v‖^2)
    (large : N*(N*(R+1)^N) ≤ s.card) :
    ∃ u ⊆ s, R < u.card ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫ := by
  obtain ⟨_,_,w,sub,_,size,proj⟩ := projection_row ne pos unit avg (by linarith only [eps])
  by_contra! bad
  have bound : ∀ b ⊆ w, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫) → b.card ≤ R := by
    intro b h k
    by_contra! lt
    obtain ⟨i,hi,j,hj,ne,le⟩ := bad b (h.trans sub) lt
    exact le.not_gt (k i hi j hj ne)
  have big : (R+1)^N ≤ w.card := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (large.trans size) pos) pos
  obtain ⟨u,h,e,g⟩ := ramsey_small (H := fun i j => ⟪x i,x j⟫)
    (fun _ _ => real_inner_comm _ _) bound big
  have k := projection_limit (x := x) (v := v)
    (fun i hi => unit i (sub (h hi))) (fun i hi => (proj i (h hi)).1) g
  rw [e] at k
  rw [← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr pos)] at eps
  exact eps.not_ge k

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A pairwise resonant family uses a screen with constant auxiliary vector. Its cost has no angular loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct BGT.Gap.Power.Rotations.TightEnd.Sketch.Spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {J K : E →L[ℝ] E}
  {t e : ℕ} {D f : Finset (Rot E)}

theorem resonant_limit (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (thin : ThinFamily f id J)
    (pairs : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → Resonance J (openingPowers t) (U⁻¹*V)) :
    f.card ≤ 2^(finrank ℝ E*t^489488) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^489461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 100) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 493360)
    (by decide : 493360 < 493361)
  have deg := degree_price big (show openingPowers t ≤ t^489363 from le_rfl) (finrank ℝ E) 100
  have decay : (tower t 493360)⁻¹^(finrank ℝ E*t^100) ≤
      invPower t (10+1)^(finrank ℝ E*t^489484) := by
    refine le_trans ?_ (resonance_decay_at (a := 100) big (scale.large big) (by decide) (by decide))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have size : finrank ℝ ℝ ≤ finrank ℝ E*t^489484 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  exact w.card (i := 10) (j := 489484) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) f id safe thin (fun _ => (1:ℝ))
    (fun _ _ => norm_one) scale.max size
    (by decide : 2+(100+489363+19) ≤ 489484) (by decide) (by decide)
    (by decide) deg decay (fun U u V v ne => Or.inr (pairs U u V v ne))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! From a biased mean to a relative rotation whose short powers all have small scalar bias. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct BGT.Gap.Power.Rotations.TightEnd.Sketch.Spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {J K : E →L[ℝ] E}
  {t e i : ℕ} {D f : Finset (Rot E)}

theorem bridge_pair (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (low : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (ne : f.Nonempty) (hi : invPower t i ≤ meanScore f) (cap : i+1 ≤ 452516)
    (size : t^(i+1)*(t^(i+1)*(2^(finrank ℝ E*t^489488)+1)^(t^(i+1))) ≤ f.card) :
    ∃ U ∈ f, ∃ V ∈ f, invPower t (i+1) ≤ |tau (op (U⁻¹*V))| ∧ RawOpening t J (U⁻¹*V) := by
  have fwd := invPower_gain big (show i < i+1 by omega) (by norm_num : (9:ℝ) ≤ 6000001)
  have eps : 8*(((t^(i+1):ℕ):ℝ))⁻¹ < meanScore f := by
    change 8*invPower t (i+1) < _
    linarith only [fwd,invPower_pos big (i+1),hi]
  obtain ⟨u,sub,many,high⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun U _ => point_unit U) (mean_id f) eps size
  have dyn : SafeFamily t D J u id := fun U h V k => safe U (sub h) V (sub k)
  have thin : ThinFamily u id J := by
    intro U h V k ne
    have w := SafePair.first (dyn U h V k) 1 ((by decide : 1 ≤ 2).trans (openingPowers_two big))
    rw [pow_one] at w
    exact Early.small b w (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (low U (sub h) V (sub k) ne)
  by_contra! absent
  apply many.not_ge
  apply resonant_limit big scale s b dyn thin
  intro U h V k ne
  have z := high U h V k ne
  rw [point,point,frame_pair] at z
  have l : invPower t (i+1) ≤ |tau (op (U⁻¹*V))| := by
    apply le_trans _ (le_abs_self _)
    change meanScore f/8 < _ at z
    linarith only [z,fwd,hi,invPower_pos big (i+1)]
  exact (SafePair.start_or_high (dyn U h V k) big b ((invPower_mono big cap).trans l)).resolve_left
    (absent U (sub h) V (sub k) l)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Restart via a translate packing on the phase-labelled mesh. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem arc_restart {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2094809)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*invPower t 200 ≤ invPower t 100 := invPower_gain big (by decide) (by norm_num)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (arc_fine big) gap ?_
    intro y hy X hx
    obtain ⟨Y,hy,c,_⟩ := o.net (y*X) (by
      refine pow_subset_pow_right (Ready.has_one p)
        (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
      rw [pow_add]
      exact mul_mem_mul (ss hy) (o.words (sub (sf hx))))
    exact ⟨Y,hy,c⟩
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The sampled orbit retains enough separated points for the Ramsey argument after the mean iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t k d j z : ℕ}

theorem ramsey_cost (big : 6000001 ≤ t) (dp : 0 < d) (modest : z ≤ 461500)
    (budget : k ≤ d*t^2094799) :
    2^k*(t^(z+1)*(t^(z+1)*(2^(d*t^489488)+1)^(t^(z+1)))) ≤ 2^(d*t^2094809) := by
  let M := d*t^489488
  let N := t^(z+1)
  have p : 0 < t := by omega
  have mp : 0 < M := Nat.mul_pos dp (pow_pos p _)
  have u : 2^M+1 ≤ 2^(M+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have h : N ≤ 2^N := (Nat.lt_two_pow_self (n := N)).le
  have half : M*N ≤ d*t^2094799 := by
    unfold M N
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by omega))
  have m : N ≤ M*N := Nat.le_mul_of_pos_left _ mp
  have wide : 5*(d*t^2094799) ≤ d*t^2094809 := by
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right p (by decide)
  refine (Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul h (Nat.mul_le_mul h
    (Nat.pow_le_pow_left u N)))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,add_mul,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq (Rot E)] {J K : E →L[ℝ] E} {S₀ : Type} [Finite S₀] {S : Finset S₀}
  {R : S₀ → Rot E} {i h q : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q P : Submodule ℝ E}
  {a b c : Finset (Rot E)}

theorem bridge_size (p : Ready big i h S R J K) (r : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (price : c.card ≤ 2^k*a.card)
    (budget : k ≤ finrank ℝ E*t^2094799) (modest : z ≤ 461500) :
    t^(z+1)*(t^(z+1)*(2^(finrank ℝ E*t^489488)+1)^(t^(z+1))) ≤ a.card := by
  let := Ready.nontrivial p
  obtain ⟨s,sub,ap,many⟩ := Sampling.stair_letters p r j
  have cover (V : Rot E) (w : V ∈ s) : ∃ U ∈ c, separation V U ≤ invPower t 200 := by
    obtain ⟨U,hv,g,_⟩ := o.net V (pow_subset_pow_right (Ready.has_one p)
      (by omega : orbitLength t q j ≤ 32*orbitLength t q j) (sub w))
    exact ⟨U,hv,g⟩
  choose! f mem close using cover
  have a₀ : s.card ≤ c.card := by
    refine card_le_card_of_injOn f mem ?_
    intro U u V v eq
    by_contra ne
    have f₁ := close U u
    rw [eq] at f₁
    have f₂ := close V v
    rw [separation_symm] at f₂
    apply (ap _ u _ v ne).not_ge
    refine ((separation_tri _ _ _).trans (add_le_add f₁ f₂)).trans ?_
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  exact Nat.le_of_mul_le_mul_left ((ramsey_cost big finrank_pos modest budget).trans
    (many.le.trans (a₀.trans price))) (pow_pos (by decide) _)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Restore a tested opening word from the first interval, preserving the improved trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

theorem bridge_start (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K) (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (step : j < n+t^490501) (fit : nextOpening t n ≤ t^490502) (o : ArcOrbit (relatives S R) t q j P b c)
    (thin : ∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k ≤ finrank ℝ E*t^2094799)
    (hi : invPower t z ≤ meanScore a) (lo : openIndex e+1 ≤ z) (modest : z ≤ 461500) (testCap : z+1 ≤ 452516) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ v, openIndex e+2 ≤ v ∧
      v ≤ z+1 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (y : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub y))
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun U u V y => Ready.opening_safe p (mem U u V y) (first_short q step (by unfold nextOpening at fit; omega))
  obtain ⟨U,u,V,y,trace,raw⟩ := bridge_pair big scale p.units none safe
    (fun X x Y y => thin X (sub x) Y (sub y)) ne hi (by omega)
    (bridge_size p d o price budget modest)
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) (mem U u V y)
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (middle_room big q step)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ z+1) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,cap,g⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
