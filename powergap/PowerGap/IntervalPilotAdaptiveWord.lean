/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotArcStep
public import PowerGap.IntervalPilotArcWindow
public import PowerGap.IntervalPilotCircleKernel
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotKernelBase
public import PowerGap.IntervalPilotKernelCost
public import PowerGap.IntervalPilotRotationMean
public import PowerGap.IntervalPilotSampleSelection
public import PowerGap.PilotPrelude

/-! A trace lower bound seeds the projected score. The loss requires only first-power accuracy in the trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_slack {b i : ℕ} (big : 6000001 ≤ t) (lo : 3 ≤ i)
    (small : exceptionalRatio P ≤ invPower t (b+4))
    (seed : invPower t (b+b+1) ≤ rayScore P a) (test : rayScore P a < invPower t i) :
    10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a := by
  let m := rayScore P a
  let p := exceptionalRatio P
  have h : 0 ≤ m := (invPower_pos big _).le.trans seed
  have ep : 0 ≤ p := (sq_nonneg _).trans (ray_ratio _)
  have v : p^2 ≤ invPower t ((b+4)+(b+4)) := by
    rw [← invPower_mul,← sq]
    exact pow_le_pow_left₀ ep small 2
  have k : (6000001:ℝ)^2*invPower t (b+4+(b+4)) ≤ invPower t (b+b+1) := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : b+b+2 < b+4+(b+4))
      (by norm_num)) (by norm_num : (0:ℝ) ≤ 6000001)).trans
        (invPower_gain big (by omega) (by norm_num))
  have q : (6000001:ℝ)^2*invPower t i ≤ 1 := by
    rw [sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : 1 < i) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 6000001)).trans ?_
    exact (invPower_gain big (by decide : 0 < 1) (by norm_num)).trans_eq (by simp [invPower,power])
  have g : (6000001:ℝ)^2*m ≤ 1 :=
    (mul_le_mul_of_nonneg_left test.le (by norm_num : (0:ℝ) ≤ 6000001^2)).trans q
  have u : (6000001:ℝ)^2*p^2 ≤ m :=
    ((mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans k).trans seed
  change 10^10*(m+p)^2 ≤ m
  linarith only [h,mul_le_mul_of_nonneg_right g h,u,sq_nonneg (m-p)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Repeat the projected step until the desired threshold, using the same set of centers at every step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1500000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

variable {a b c : Finset (Rot E)} {j k n e b₀ r ℓ : ℕ}

theorem ray_start_cost (big : 6000001 ≤ t) (fit : b₀+b₀+3 ≤ 286199) :
    10^6 * invPower t 286199 ≤ invPower t (b₀+b₀+1) := by
  rw [show (10:ℝ)^6 = 1000*1000 by norm_num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (invPower_gain big
    (by omega : b₀+b₀+2 < 286199) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (invPower_gain big (by omega) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Grow the projected mean from either sign of the trace, using coarse labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

omit [DecidableEq (Rot E)] in
theorem arc_seed [Nontrivial E] (P : Submodule ℝ E) (h : a.Nonempty)
    (s : u ≤ |tau (rotMean a)|) :
    u ≤ ‖frame (rayMean P a)‖ + exceptionalRatio P := by
  have j := inner_estimate (frame (rayMean P a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  have f := (proj_thin P _ (small_rotMean h)).trans
    (show dR P * (dR E)⁻¹ ≤ exceptionalRatio P from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (dR_nonneg _)))
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one,map_sub] at j
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one]
  refine s.trans (abs_le.mpr ?_)
  constructor <;> linarith only [abs_le.mp j,abs_le.mp f]

omit [DecidableEq (Rot E)] in
theorem arc_start [Nontrivial E] {b : ℕ} (big : 6000001 ≤ t)
    (h : a.Nonempty) (s : invPower t b ≤ |tau (rotMean a)|)
    (small : exceptionalRatio P ≤ invPower t (b+4)) :
    invPower t (b+b+1) ≤ rayScore P a := by
  have p := arc_seed P h s
  have f := small.trans (invPower_mono big (by omega : b+1 ≤ b+4))
  have k := invPower_gain (c := 2) big (by omega : b < b+1) (by norm_num)
  have l : invPower t b ≤ 2*‖frame (rayMean P a)‖ := by linarith only [p,f,k]
  have z := pow_le_pow_left₀ (invPower_pos big b).le l 2
  rw [sq,invPower_mul,mul_pow] at z
  have g := invPower_gain (c := 4) big (by omega : b+b < b+b+1) (by norm_num)
  unfold rayScore
  linarith only [z,g]

variable {e b₀ r ℓ : ℕ}

theorem arc_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 286199) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧
      (invPower t ℓ ≤ rayScore P f ∨
       (1999/1000)^n*invPower t (b₀+b₀+1) ≤ rayScore P f) := by
  induction n with
  | zero =>
    exact ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,.inr (by simpa using seed)⟩
  | succ w ih =>
    obtain ⟨a,r,ne,z,g⟩ := ih
    by_cases hit : invPower t ℓ ≤ rayScore P a
    · have y : 2^charges t k w ≤ (2:ℕ)^charges t k (w+1) := by
        rw [charges]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨a,r,ne,z.trans (Nat.mul_le_mul_right _ y),.inl hit⟩
    have f := g.resolve_left hit
    have start := (le_mul_of_one_le_left (invPower_pos big _).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1999/1000) (n := w))).trans f
    obtain ⟨g,q,v,card,score⟩ := Design.arc_step p d eq o r ne z
      ((ray_start_cost big fit).trans start) (ray_slack big lo small start (lt_of_not_ge hit))
    refine ⟨g,q.trans r,v,card,.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans score

theorem arc_finish (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 286199) (hi : invPower t b₀ ≤ |tau (rotMean b)|)
    (len : b₀+b₀+1 ≤ r+ℓ) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k (rounds t r)*f.card ∧
      invPower t ℓ ≤ meanScore f := by
  let := Ready.nontrivial p
  have seed := arc_start big (o.nonempty (Ready.has_one p)) hi small
  obtain ⟨f,z,u,v,y⟩ := arc_path (n := rounds t r) p d eq o price lo small fit seed
  refine ⟨f,z,u,v,le_trans ?_ (ray_score_le P f)⟩
  rcases y with y|y
  · exact y
  refine le_trans ?_ (le_trans (mul_le_mul (rounds_growth t r).le (invPower_mono big len)
    (invPower_pos big _).le (by positivity)) y)
  rw [invPower,invPower,← power_mul t r ℓ,mul_inv,← mul_assoc,mul_inv_cancel₀
    (power_pos big _).ne',one_mul]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Restart via a translate packing on the phase-labelled mesh. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem arc_restart {ℓ : ℕ} (fit : ℓ+8 < 4510) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^287209)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The filtered conjugacy window, paying once for a coarse mesh and once for its fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Ready.arc_generic_count (arc : ArcScale t e (finrank ℝ E))
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 4490) (lo : 20 ≤ l)
    (jw : j ≤ n) (dim : ((Rotations.Interval.Pilot.splitAt e)+25)+(l+2)+(l+2) < e)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j)
    (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2)
    (rk : finrank ℝ H ≤ finrank ℝ E*t^(286699-l))
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^((286799-(l+l+l))+4+1))*b.card := by
  let := Ready.nontrivial p
  refine Ready.mesh_count p arc jw none dim (by omega) pos len z' g v ?_
  intro B F safe thin moved
  exact SafeFamily.projected safe big arc p.units none thin fit (by omega) (by omega)
    (by omega) (by omega) cut rk moved

theorem Ready.arc_gap_count (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 4490) (lo : 20 ≤ l)
    (sharp : 287399+3*l ≤ max 290429 (e+900)) (jw : j ≤ n)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j) (u : SparseAd t e W H)
    (_light : Disc.Light (t^(powerLength t (finrank ℝ E))) W)
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l))*b.card := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have high : ¬ 300002 ≤ e := Nat.not_le.mpr (Nat.lt_succ_of_le scale.hi)
  have len : t^(powerLength t (finrank ℝ E)) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega) ((powerLength_hi _ _).trans
      ((by decide : 18000 ≤ 287395).trans scale.lo))).trans scale.lower
  refine le_trans (Ready.arc_generic_count arc p fit lo jw (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega) none z'
    (pow_pos (by omega) _) len u.2.2 (orbit_projected_rank big arc (by omega) fit sharp u) g v) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold gapCharge; omega))))

theorem Design.arc_gap_window (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 587405 ≤ 284300+286899+r)
    (fit : l+2 ≤ 4490) (lo : 20 ≤ l) (sharp : 287399+3*l ≤ max 290429 (e+900))
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q (z+t^r)) J)
    (room : z+t^r ≤ t^20450) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge l)))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have lower := scale.lo
  have pay : 587405 ≤ e+gapCharge l+r := by unfold gapCharge; omega
  obtain ⟨H,u⟩ := seed.cut big scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.arc_window p scale pay
    (by unfold gapCharge; omega) z room none
  have r' := length_mono t q zj
  have step := jw.trans_le room
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z' : W ∈ (relatives s₀ R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) r' w
  have y := Ready.arc_gap_count scale p fit lo sharp jw.le none z' u seed.2 g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,b,c,⟨step,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A trace exponent governs the cost of the comparison, the number of conditioning steps and the accuracy of the score calculation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapIndex (b : ℕ) := (b-6)/2
def gapGain (b : ℕ) := b+b+2-gapIndex b

theorem gap_index_fits (lo : 400 < b₀) (hi : b₀ ≤ 8982) :
    20 ≤ gapIndex b₀ ∧ gapIndex b₀+2 ≤ 4490 ∧
    (gapIndex b₀+2)+(gapIndex b₀+2) < b₀-1 ∧
    b₀+b₀ ≤ gapGain b₀+((gapIndex b₀-3)+2) := by
  unfold gapGain gapIndex
  omega

theorem gap_cost (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : 400 < b₀) (hi : b₀ ≤ 8982) (step : n ≤ rounds t (gapGain b₀)) :
    charges t (2*(d*t^(gapCharge (gapIndex b₀)))) n+20*d ≤ d*t^287209 := by
  apply charge_budget (z := gapGain b₀+200) big dp _ _ step
  all_goals simp only [gapGain, gapCharge, gapIndex]; omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Either outcome of the alternating graph argument contradicts a gap on the enlarged window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_conflict (big : 6000001 ≤ t) (rank : 287379+(l+l) ≤ e+1) (sharp : 287399+3*l ≤ max 290429 (e+900))
    (one : 1 ∈ D) (step : j ≤ n) (level : 20 ≤ l)
    (none : GapAt t e l (D^gapSpan t q n) J)
    (good : HigherStart t (l-3) J (D^(6*orbitLength t q j))) : False := by
  have tight : arcThreshold t e ^ 2 < invPower t ((l-3+4+100)+(l-3+4+100)) := by
    rw [arcThreshold,sq,invPower_mul]
    exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega) (by norm_num))
  have room := gap_wide_twelve big q step
  rcases good with ⟨V,v,hi,d⟩|⟨V,v,y,u⟩
  · rw [← pow_mul] at v
    have m := pow_subset_pow_right one (show 6*orbitLength t q j*2 ≤ gapSpan t q n by omega) v
    exact tight.not_ge
      (d.trans (none.upper V m hi))
  have m := pow_subset_pow_right one (show 6*orbitLength t q j ≤ gapSpan t q n by omega) v
  have g := (y.trans (Complex.abs_re_le_norm (ctau J (op V)))).trans (none.lower V m u)
  exact ((lt_mul_of_one_lt_left (invPower_pos big (l+2))
    (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega : (l-3)+4 < l+2) (by norm_num))).not_ge g

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A successful first ascent violates the proposed gap in the trace spectrum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^14102) :
    12*orbitLength t q j ≤ openingSpan t q := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 12963 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem opening_conflict (big : 6000001 ≤ t)
    (rank : 287379+(openIndex e+openIndex e) ≤ e+1)
    (one : 1 ∈ D) (step : j ≤ t^14102)
    (none : NoStart t e (D^openingSpan t q) J)
    (good : HigherStart t (openIndex e-3) J (D^(6*orbitLength t q j))) : False :=
  gap_conflict big rank (by unfold openIndex openDim at *; omega) one step (by have := openIndex_range e; omega) none good

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A uniform polynomial length allowance for enlarging the small initial deficit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def arcSteps (t : ℕ) := 150*(Nat.log 2 t+1)*150000

theorem enough_arc (big : 6000001 ≤ t) :
    1 ≤ (1+(1:ℝ)/200)^(arcSteps t)*invPower t 150000 := by
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _),arcSteps,pow_mul,pow_mul]
  have h : (2:ℝ) ≤ (1+1/200)^150 := by
    have r : (1:ℝ)+25*(1/200) ≤ (1+1/200)^25 := by norm_num
    rw [show 150=25*6 by decide,pow_mul]
    exact le_trans (by norm_num : (2:ℝ) ≤ (1+25*(1/200))^6)
      (pow_le_pow_left₀ (by norm_num) r _)
  have g : (t:ℝ) ≤ 2^(Nat.log 2 t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  rw [power,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (g.trans (pow_le_pow_left₀ (by norm_num) h _)) _

theorem arc_steps_length (big : 6000001 ≤ t) : 2^arcSteps t ≤ t^45000000 := by
  have r : 2^(Nat.log 2 t+1) ≤ t^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  rw [arcSteps,Nat.mul_comm 150,pow_mul,pow_mul,show 45000000 = 2*150*150000 by decide,
    pow_mul t,pow_mul t]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r _) _

theorem initial_deficit (big : 6000001 ≤ t) (e : ℕ) :
    invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ arcThreshold t e ^ 2 := by
  rw [arcThreshold,sq,invPower_mul]
  exact invPower_mono big (by omega)

theorem adaptive_gain (big : 6000001 ≤ t) (lo : 287395 ≤ e)
    (h : invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ 1-r) (b : 1/100 ≤ r)
    (v : s ≤ r^2 + 2*invPower t (e-((Rotations.Interval.Pilot.splitAt e)+3))) :
    (1+1/200)*(1-r) ≤ 1-s := by
  have d := invPower_gain big (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega : e-((Rotations.Interval.Pilot.splitAt e)+10) < e-((Rotations.Interval.Pilot.splitAt e)+3)) (by norm_num : (400:ℝ) ≤ 6000001)
  have p := (invPower_pos big _).le.trans h
  linarith only [h,v,d,mul_le_mul_of_nonneg_right b p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every word used to resolve the initial trace gap fits before the first long interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 45100000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem span_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ openingSpan t q := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := opening_wide_twelve big q (Nat.zero_le _)
  omega

theorem opening_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20000) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem span_room (big : 6000001 ≤ t) (q : ℕ) :
    t^45000001*openingSpan t q ≤ orbitLength t q (t^20210) := by
  have p : 0 < t := by omega
  have poly := opening_poly big (by decide : 45012964 ≤ (6000001:ℕ)^2)
  have room : t^20000+1+(5*t^14102+t^20000)+(1+t^20161) ≤ 5*t^20210+t^20000 := by
    have a := Nat.pow_le_pow_right p (by decide : 20000 ≤ 20161)
    have b := Nat.pow_le_pow_right p (by decide : 14102 ≤ 20161)
    have c : 8*t^20161 ≤ t^20210 :=
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
      ((pow_succ' t 20161).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
    have r : 1 ≤ t^20161 := Nat.one_le_pow _ _ p
    omega
  rw [openingSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^45012964*2)*2^(5*t^14102+t^20000)*(2*2^(t^20161)))*(q+1) := by
        rw [show 45012964 = 45000001+12963 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20000)*2)*2^(5*t^14102+t^20000)*(2*2^(t^20161)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An error allowance depending on the block dimension, used only for the first moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

open scoped commutatorElement

theorem Design.precise (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) :
    ∃ U ∈ (relatives s₀ R)^(2*q),
      ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ 2*invPower t (e-((Rotations.Interval.Pilot.splitAt e)+3)) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  have hi : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have rk : dR Q ≤ power t (Rotations.Interval.Pilot.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have allowance := rank_allowance (s := (2*(Rotations.Interval.Pilot.splitAt e)+1)-e) big hi rk (dR_nonneg Q) (by omega)
  have lo : 287395 ≤ e := le_trans (by decide) scale.lo
  have top := scale.hi
  have hr := scale.remaining
  rw [scale.split_eq] at hr
  have ab := relaxed_errors (h := 0) (l := e-((Rotations.Interval.Pilot.splitAt e)+3)) big p.dim d.moments d.sym
    p.units (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
    (by rw [pow_zero]; exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
    hi allowance (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega)
  obtain ⟨u,hu,err,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) ab ab
  have c : Commute J (op u.2) := (atom_central p d hu).1
  have m := (read_errors big err).1.meets p.units x (commute_spun c j z)
  exact ⟨u.2,atom_word p d hu,commutator_first p.units c (by simp) m⟩

theorem Design.adaptive_square (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) (high : 1/100 < bias J V) :
    ∃ W ∈ (relatives s₀ R)^(2*n+4*q),
      invPower t 100 ≤ tau (op W) ∧
      bias J W ≤ (bias J V)^2 + 2*invPower t (e-((Rotations.Interval.Pilot.splitAt e)+3)) := by
  obtain ⟨U,u,h⟩ := d.precise scale p v
  have sqr : SquaresBias 0 (2*invPower t (e-((Rotations.Interval.Pilot.splitAt e)+3))) J V ⁅V,U⁆ :=
    ⟨h,fun l => False.elim (high.not_ge l),fun _ => by simp [Disc.Light]⟩
  refine ⟨_,word_commutator (relatives_inv _ _) v u,?_,sqr.upper⟩
  have lo : 287395 ≤ e := le_trans (by decide) scale.lo
  linarith only [sqr.real,pow_le_pow_left₀ (by norm_num) high.le 2,
    invPower_tiny big (by decide : 1 ≤ 100),invPower_tiny big (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega : 1 ≤ e-((Rotations.Interval.Pilot.splitAt e)+3))]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Commutators with a dimension dependent error move the trace out of the near-scalar range at polynomial cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.adaptive_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (start : invPower t 100 ≤ tau (op V)) (deficit : invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ 1-bias J V)
    (k : ℕ) :
    ∃ m, m+4*q ≤ 2^k*(n+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m, invPower t 100 ≤ tau (op W) ∧
      (bias J W ≤ 1/100 ∨ (1+1/200)^k*invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ 1-bias J W) := by
  induction k with
  | zero => exact ⟨n,by simp,V,v,start,Or.inr (by simpa using deficit)⟩
  | succ k ih =>
    obtain ⟨m,c,W,w,b,h⟩ := ih
    by_cases a : bias J W ≤ 1/100
    · exact ⟨m,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _))),W,w,b,Or.inl a⟩
    have s := h.resolve_left a
    have g : invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ 1-bias J W :=
      (le_mul_of_one_le_left (invPower_pos big _).le (one_le_pow₀ (by norm_num))).trans s
    obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p w (not_le.mp a)
    refine ⟨_,length_twice c,Z,z,kz,Or.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left s (by norm_num)).trans
      (adaptive_gain big (le_trans (by decide) scale.lo) g (le_of_not_ge a) up)

theorem Design.adaptive_stop (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (b : 1/100 < bias J V) (deficit : arcThreshold t e ^ 2 ≤ 1-bias J V) :
    ∃ m, m+4*q ≤ 2^arcSteps t*(2*n+4*q+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m,
      invPower t 100 ≤ tau (op W) ∧ bias J W ≤ 1/100 := by
  have g := (initial_deficit big e).trans deficit
  obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p v b
  have hi : invPower t (e-((Rotations.Interval.Pilot.splitAt e)+10)) ≤ 1-bias J Z :=
    (g.trans (le_mul_of_one_le_left ((invPower_pos big _).le.trans g)
      (by norm_num : (1:ℝ) ≤ 1+1/200))).trans
        (adaptive_gain big (le_trans (by decide) scale.lo) g b.le up)
  obtain ⟨m,c,W,w,a,f⟩ := d.adaptive_advance scale p z kz hi (arcSteps t)
  refine ⟨m,c,W,w,a,f.resolve_right ?_⟩
  have y := (invPower_pos big _).trans_le (a.trans (real_le_bias J _))
  have dim := scale.hi
  have l := (enough_arc big).trans (mul_le_mul_of_nonneg_left
    (invPower_mono big (by unfold Rotations.Interval.Pilot.splitAt; split <;> omega : e-((Rotations.Interval.Pilot.splitAt e)+10) ≤ 150000)) (by positivity))
  linarith only [l,y]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Resolving the preliminary alternatives gives a single positive-trace word with a long tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 45100000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.adaptive_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (start : ¬NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^20210),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.Light (t^(powerLength t (finrank ℝ E))) W := by
  have bound := openStart_range e
  have idx := openIndex_range e
  have el := scale.lo
  have cut : openStart e ≤ 13200 := by omega
  have ok : t^(((splitSize t (finrank ℝ E))+10)+openStart e) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega : 0 < t) (by rw [scale.split_eq]; omega)).trans scale.lower
  have sqr := d.can_square p cut ok
  have one := Ready.has_one p
  have le := span_base big q
  by_cases hi : ∀ V ∈ (relatives s₀ R)^openingSpan t q, 1/100 < bias J V →
      1-bias J V ≤ arcThreshold t e ^ 2
  · have bad : ¬∀ V ∈ (relatives s₀ R)^openingSpan t q,
        TwoTraces J V → bias J V ≤ invPower t (openIndex e+2) := fun z => start ⟨hi,z⟩
    push Not at bad
    obtain ⟨V,v,u,hv⟩ := bad
    obtain ⟨W,w,con⟩ := sqr _ v
    have l : 2*openingSpan t q+4*q ≤ t^45000001*openingSpan t q :=
      le_trans (by omega : 2*openingSpan t q+4*q ≤ 6*openingSpan t q)
        (Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide) _)))
    exact ⟨W,pow_subset_pow_right one (l.trans (span_room big q)) w,
      (keep_bias big (show invPower t (openIndex e+2) ≤ bias J V from hv.le)
        (by unfold openStart; omega) le_rfl).trans con.real,con.tail u⟩
  push Not at hi
  obtain ⟨V,v,b,g⟩ := hi
  obtain ⟨m,c,T,u,lo,small⟩ := d.adaptive_stop scale p v b g.le
  obtain ⟨U,w,r⟩ := sqr _ u
  obtain ⟨W,a,f,tail⟩ := d.can_mix p cut ok _ _ u w small (r.second small)
  have l := length_twice (length_twice c)
  have lim : 2^(arcSteps t+2)*(2*openingSpan t q+4*q+4*q) ≤
      t^45000001*openingSpan t q := by
    rw [pow_add,mul_assoc,show 45000001=45000000+1 by decide,pow_succ t 45000000,
      mul_assoc (t^45000000)]
    apply Nat.mul_le_mul (arc_steps_length big)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
    omega
  have k := (l.trans lim).trans (span_room big q)
  exact ⟨W,pow_subset_pow_right one (by omega) a,
    real_third big lo small r f (by unfold openStart; omega) le_rfl,tail⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
