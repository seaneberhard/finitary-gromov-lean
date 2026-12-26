/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctArcPrecision
public import PowerGap.SuccinctConjugateMoments
public import PowerGap.SuccinctJetRoom
public import PowerGap.SuccinctMeshReopen
public import PowerGap.SuccinctPhaseAverage
public import PowerGap.SuccinctPowerClipped
public import PowerGap.SuccinctRayPath
public import PowerGap.SuccinctScoreRows
public import PowerGap.SuccinctSummandWindow
public import PowerGap.DensityJump

/-! The available mesh pays both for the larger toll and for the restart. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]


def ObservedReserve (D : Finset (Rot E)) (t q j s : ℕ) :=
  ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧
    2^(finrank ℝ E*t^(2113859+s)) < f.card

theorem Design.observed_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : 2113859+3 ≤ k+m)
    (low : 54 ≤ k) (wp : 1 ≤ m) (z : ℕ) (room : z+t^m ≤ t^465490)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ s, ObservedReserve (relatives S R) t q j s ∧
    ∃ a c : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^(k+s))*a.card := by
  let := Ready.nontrivial p
  let sizes (j x : ℕ) := ∃ a, Mesh J ((relatives S R)^orbitLength t q j) a ∧ a.card = x
  have cap : ∀ j ≤ z+t^m, ∀ c, sizes j c → c ≤ 2^(finrank ℝ E*t^5000000) := by
    rintro j hj c ⟨a,h,rfl⟩
    have cut := d.terminal_crude (k:=5000001) (m:=0) p scale (by omega) (hj.trans room) h
    rw [pow_zero,mul_one] at cut
    exact cut
  obtain ⟨s,_,r,lo,up,left,right⟩ := mesh_price_index big wp fee sizes cap
  have sub : gapSpan t q (r+t^(m-1)) ≤ gapSpan t q (z+t^m) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (length_mono t q up))
  obtain ⟨j,rj,top,a,c,ha,hc,y⟩ := d.telescope_mesh (k:=k+s) (m:=m-1) p scale
    (by omega) r (fun B v => right B.card ⟨B,v,rfl⟩)
    (b.subset (pow_subset_pow_right (Ready.has_one p) sub))
  refine ⟨j,lo.trans rj,top.trans_le up,s,?_,a,c,ha,hc,y⟩
  rcases left with x|⟨_,⟨f,hf,rfl⟩,price⟩
  · subst s
    exact Sampling.stair_letters p d j
  · refine ⟨f,hf.subset.trans (pow_subset_pow_right (Ready.has_one p)
        (length_mono t q rj)),?_,price⟩
    intro U u V v uv
    exact ((invPower_tiny big (by decide : 1 ≤ 100)).trans (by norm_num : (1:ℝ)/6000001 ≤ 1)).trans_lt (hf.apart U u V v uv)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

theorem observed_restart {s₁ : ℕ} {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c)
    (reserve : ObservedReserve (relatives S R) t q j s₁) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^(2113859+s₁))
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
  obtain ⟨s,ss,ap,more⟩ := reserve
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Grow the projected mean from either sign of the trace, using coarse labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
    (fit : b₀+b₀+3 ≤ 2112849) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧
      (invPower t ℓ ≤ rayScore P f ∨
       (15999/8000)^n*invPower t (b₀+b₀+1) ≤ rayScore P f) := by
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
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 15999/8000) (n := w))).trans f
    obtain ⟨g,q,v,card,score⟩ := Design.arc_step p d eq o r ne z
      ((ray_start_cost big fit).trans start) (ray_slack big lo small start (lt_of_not_ge hit))
    refine ⟨g,q.trans r,v,card,.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans score

theorem arc_finish (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 2112849) (hi : invPower t b₀ ≤ |tau (rotMean b)|)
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! The first interval may pay a larger mean exponent. A Ramsey argument returns the gain as a new trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

def bridgeIndex (e v : ℕ) := max (openIndex e) (min (v-2) 447600)
def bridgeGain (e v : ℕ) := 2*v+5-bridgeIndex e v

theorem bridge_last (e : ℕ) :
    min (2*e+55) 5114055 ≤ e+windowPrice (openIndex e) (openIndex e+2)+462341 := by
  unfold windowPrice openIndex
  omega

theorem bridge_screen_fee (lo : openIndex e+2 < v) (top : v ≤ 442991)
    (short : ¬ min (2*e+55) 5114055 ≤ e+windowPrice (bridgeIndex e v) v+462341) :
    e ≤ 2556160+2*v ∧ e-2*v+40+4 ≤ windowPrice (bridgeIndex e v) v-1+462341 := by
  unfold windowPrice bridgeIndex at *
  omega

theorem bridge_charge (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : openIndex e+2 ≤ v) (top : v ≤ 442991) :
    charges t (2*(d*t^(windowPrice (bridgeIndex e v) v))) (rounds t (bridgeGain e v))
        ≤ d*t^2113849 := by
  have fit : (bridgeGain e v+42)*8000 ≤ (bridgeGain e v+191)*7999 := by
    unfold bridgeGain bridgeIndex
    omega
  exact (Nat.le_add_right _ _).trans (charge_budget big dp
    (by unfold windowPrice; omega) (by unfold windowPrice bridgeGain bridgeIndex; omega)
    le_rfl fit)

theorem Design.preliminary_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (w : W ∈ (relatives S R)^orbitLength t q n)
    (lo : openIndex e+2 < v) (sharp : 2*v+2114049 ≤ e+34) (start : OpeningWord t v J W)
    (fit : nextOpening t n ≤ t^462342) :
    ∃ W' ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W' := by
  let := Ready.nontrivial p
  have top := start.hi
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have first : n+t^462341 ≤ t^462342 := by unfold nextOpening at fit; omega
  by_contra bad
  have fee (a : Finset (Rot E)) (m : Mesh J ((relatives S R)^orbitLength t q (n+t^462341)) a) :
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice (bridgeIndex e v) v-1)*t^462341) := by
    by_cases ok : min (2*e+55) 5114055 ≤ e+windowPrice (bridgeIndex e v) v+462341
    · have room := first.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 462342 ≤ 465490))
      exact d.terminal_crude p scale ok room m
    obtain ⟨small,pay⟩ := bridge_screen_fee lo top ok
    refine (Ready.terminal_screen p scale none fit lo top sharp small bad m).trans ?_
    rw [mul_assoc,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) pay))
  obtain ⟨j,step,b,c,o,thin,card,y⟩ := d.preliminary scale p none w lo.le sharp start first
    (by unfold bridgeIndex; omega) (by unfold bridgeIndex; omega)
    (by unfold bridgeIndex; omega) fee
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.Succinct.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.Succinct.splitAt e)+(v+4) < e := by have := window_split scale.lo; omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  have high : openIndex e+1 ≤ bridgeIndex e v := le_trans (by omega : openIndex e+1 ≤ min (v-2) 447600) (le_max_right _ _)
  have base : 3 ≤ bridgeIndex e v := by omega
  have limit : bridgeIndex e v ≤ 447600 := by
    exact max_le (by omega) (min_le_right _ _)
  have small : bridgeIndex e v+1 < v := by
    have h : bridgeIndex e v ≤ v-2 := max_le (by omega) (min_le_left _ _)
    omega
  have pre : v+v+1 ≤ bridgeGain e v+bridgeIndex e v := by unfold bridgeGain; omega
  obtain ⟨f,r,n,cost,z⟩ := arc_finish (r := bridgeGain e v) (ℓ := bridgeIndex e v) p d
    (P := P) rfl o card base pp (by omega) y pre
  obtain ⟨W',w',v',l,h,g⟩ := bridge_start p d arc none step fit
    o thin r n cost (bridge_charge big finrank_pos lo.le top) z
    high limit (by omega)
  clear cost card
  exact bad ⟨_,w',v',l,h.trans_lt small,g⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Iterate preliminary intervals until the original mean threshold is within budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

theorem first_fits (big : 6000001 ≤ t) (p : v ≤ 442991) :
    0+(2*v+1)*t^462341 ≤ t^462342 := by
  rw [zero_add,pow_succ' t 462341]
  exact Nat.mul_le_mul_right _ (by omega)

theorem next_fits {r : ℕ} (le : r < v)
    (fit : n+(2*v+1)*t^462341 ≤ t^462342) :
    nextOpening t n+(2*r+1)*t^462341 ≤ t^462342 := by
  unfold nextOpening
  rw [add_assoc,← add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2+(2*r+1) ≤ 2*v+1)) _).trans fit

theorem Design.least_opening (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ n, n+t^462341 ≤ t^462342 ∧ ∃ W ∈ (relatives S R)^orbitLength t q n,
      2*(openIndex e+2)+2114049 ≤ e+34 ∧ OpeningWord t (openIndex e+2) J W := by
  let good (v : ℕ) := openIndex e+2 ≤ v ∧ 2*v+2114049 ≤ e+34 ∧
    ∃ n, n+(2*v+1)*t^462341 ≤ t^462342 ∧
      ∃ W ∈ (relatives S R)^orbitLength t q n, OpeningWord t v J W
  have ex : ∃ v, good v := by
    obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
    exact ⟨v,lo,sharp,0,first_fits big start.hi,W,w,start⟩
  let u := Nat.find ex
  obtain ⟨lo,sharp,z,fit,W,w,start⟩ : good u := Nat.find_spec ex
  rcases lo.eq_or_lt with eq|hi
  · have a := Nat.le_mul_of_pos_left (t^462341) (Nat.succ_pos (2*u))
    rw [eq]
    exact ⟨z,(Nat.add_le_add_left a _).trans fit,W,w,sharp,start⟩
  have cap : nextOpening t z ≤ t^462342 := by
    unfold nextOpening
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*u+1)) _).trans fit
  obtain ⟨Y,y,r,l,h,s⟩ := d.preliminary_advance scale p none w hi sharp start cap
  have gr : good r := ⟨l,by omega,_,next_fits h fit,Y,y,s⟩
  exact (h.not_ge (Nat.find_min' ex gr)).elim

theorem Design.second_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 442991 ∧ 2*v+2114049 ≤ e+34 ∧ ∃ j < t^462342, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  obtain ⟨z,fit,W,w,sharp,start⟩ := d.least_opening scale p none
  have room := fit.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 462342 ≤ 465490))
  obtain ⟨j,step,b,c,o,_,card,y⟩ := d.preliminary scale p none w le_rfl sharp start
    fit le_rfl (by omega) (by omega) (fun _ => d.terminal_crude p scale (bridge_last e) room)
  exact ⟨_,le_rfl,start.hi,sharp,j,step.trans_le fit,b,c,o,card,y⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The filtered conjugacy window, paying once for a coarse mesh and once for its fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_window_room (low : 2114045 ≤ e) (h : ¬ 2535660 ≤ e)
    (sharp : 2*l ≤ min 309576 (max 2016 (min e 3000001-2535660+16))) :
    Rotations.Succinct.splitAt e + 25 + (l+2)+(l+2) < e := by
  have a : 2*l ≤ 2016 := by omega
  clear sharp h
  rw [splitAt_eq]
  omega

theorem Ready.arc_generic_count (arc : ArcScale t e (finrank ℝ E)) (_small : l ≤ 1008)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (jw : j ≤ n) (dim : ((Rotations.Succinct.splitAt e)+25)+(l+2)+(l+2) < e)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j)
    (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2)
    (rk : finrank ℝ H ≤ finrank ℝ E*t^(2113349-l))
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^((2113449-(l+l+l))+4+1))*b.card := by
  let := Ready.nontrivial p
  refine Ready.mesh_count p arc jw none dim (by omega) pos len z' g v ?_
  intro B F safe thin moved
  exact SafeFamily.projected safe big arc p.units none thin fit (by omega) (by omega)
    (by omega) (by omega) cut rk moved

theorem Ready.arc_gap_count (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (sharp : 2*l ≤ min 309576 (max 2016 (min e 3000001-2535660+16))) (jw : j ≤ n)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j) (u : SparseAd t e W H)
    (light : Disc.Light (t^(powerLength t (finrank ℝ E))) W)
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l))*b.card := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  by_cases high : 2535660 ≤ e
  · have top := scale.hi
    obtain ⟨fund,par⟩ := ordinary_payment pilot big scale p.dim high lo (by omega) (by omega)
    exact Ready.high_gap p fund par (window_edge scale (by omega) (by omega))
      jw none z' (Disc.Light.allowance light) g v
  have len : t^(powerLength t (finrank ℝ E)) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega) ((powerLength_hi _ _).trans
      ((by decide : 464840 ≤ 2114045).trans scale.lo))).trans scale.lower
  refine le_trans (Ready.arc_generic_count arc (by omega) p fit lo jw (gap_window_room scale.lo high sharp) none z'
    (pow_pos (by omega) _) len u.2.2 (orbit_projected_rank big arc (by omega) fit sharp u) g v) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold gapCharge; omega))))

theorem Design.arc_gap_window (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (cost : 5114055 ≤ 2535560+2113549+r)
    (fit : l+2 ≤ 311557) (lo : 20 ≤ l) (sharp : 2*l ≤ min 309576 (max 2016 (min e 3000001-2535660+16)))
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q (z+t^r)) J)
    (room : z+t^r ≤ t^465490) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ s, ObservedReserve (relatives s₀ R) t q j s ∧
    ∃ b c, ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge l+s)))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  have fee : 2113859+3 ≤ gapCharge l+r := by unfold gapCharge; omega
  have rp : 1 ≤ r := by unfold gapCharge at fee; omega
  obtain ⟨H,u⟩ := seed.cut big scale
  obtain ⟨j,zj,jw,s,res,a,c,g,f,hi⟩ := d.observed_window p scale fee
    (by unfold gapCharge; omega) rp z room none
  have r' := length_mono t q zj
  have step := jw.trans_le room
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z' : W ∈ (relatives s₀ R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) r' w
  have y := Ready.arc_gap_count pilot scale p fit lo sharp jw.le none z' u seed.2.1 g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,s,res,b,c,⟨step,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  have y' : a.card ≤ 2^(finrank ℝ E*t^(gapCharge l+s))*b.card :=
    y.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y')

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A trace exponent governs the cost of the comparison, the number of conditioning steps and the accuracy of the score calculation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapIndex (b : ℕ) := (b-6)/2
def gapGain (b : ℕ) := b+b+2-gapIndex b

theorem gap_index_fits (lo : 400 < b₀) (hi : b₀ ≤ 623116) :
    20 ≤ gapIndex b₀ ∧ gapIndex b₀+2 ≤ 311557 ∧
    (gapIndex b₀+2)+(gapIndex b₀+2) < b₀-1 ∧
    b₀+b₀ ≤ gapGain b₀+((gapIndex b₀-3)+2) := by
  unfold gapGain gapIndex
  omega

theorem gap_cost (s : ℕ) (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : 400 < b₀) (hi : b₀ ≤ 623116) (step : n ≤ rounds t (gapGain b₀)) :
    charges t (2*(d*t^(gapCharge (gapIndex b₀)+s))) n+20*d ≤ d*t^(2113859+s) := by
  apply charge_budget (z := gapGain b₀+200) big dp _ _ step
  all_goals simp only [gapGain, gapCharge, gapIndex]; omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Either outcome of the alternating graph argument contradicts a gap on the enlarged window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_threshold_room (rank : 2114029+(l+l) ≤ e+1) (level : 20 ≤ l)
    (sharp : 2*l ≤ min 309576 (max 2016 (min e 3000001-2535660+16))) :
    2*l+220+Rotations.Succinct.splitAt e ≤ e := by
  have a : 2*Rotations.Succinct.splitAt e ≤ e + 2111054 := by rw [splitAt_eq]; omega
  have h : Rotations.Succinct.splitAt e ≤ 2555375 := by rw [splitAt_eq]; omega
  omega

theorem gap_conflict (big : 6000001 ≤ t) (rank : 2114029+(l+l) ≤ e+1) (sharp : 2*l ≤ min 309576 (max 2016 (min e 3000001-2535660+16)))
    (one : 1 ∈ D) (step : j ≤ n) (level : 20 ≤ l)
    (none : GapAt t e l (D^gapSpan t q n) J)
    (good : HigherStart t (l-3) J (D^(6*orbitLength t q j))) : False := by
  have tight : arcThreshold t e ^ 2 < invPower t ((l-3+4+100)+(l-3+4+100)) := by
    rw [arcThreshold,sq,invPower_mul]
    exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by have := gap_threshold_room rank level sharp; omega) (by norm_num))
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A successful first ascent violates the proposed gap in the trace spectrum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^462342) :
    12*orbitLength t q j ≤ openingSpan t q := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 461203 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem opening_conflict (big : 6000001 ≤ t)
    (rank : 2114029+(openIndex e+openIndex e) ≤ e+1)
    (one : 1 ∈ D) (step : j ≤ t^462342)
    (none : NoStart t e (D^openingSpan t q) J)
    (good : HigherStart t (openIndex e-3) J (D^(6*orbitLength t q j))) : False :=
  gap_conflict big rank (by unfold openIndex at *; omega) one step (by have := openIndex_range e; omega) none good

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A uniform polynomial length allowance for enlarging the small initial deficit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def arcSteps (t : ℕ) := 150*(Nat.log 2 t+1)*1500000

theorem enough_arc (big : 6000001 ≤ t) :
    1 ≤ (1+(1:ℝ)/200)^(arcSteps t)*invPower t 1500000 := by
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

theorem arc_steps_length (big : 6000001 ≤ t) : 2^arcSteps t ≤ t^450000000 := by
  have r : 2^(Nat.log 2 t+1) ≤ t^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  rw [arcSteps,Nat.mul_comm 150,pow_mul,pow_mul,show 450000000 = 2*150*1500000 by decide,
    pow_mul t,pow_mul t]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r _) _

theorem initial_deficit (big : 6000001 ≤ t) (e : ℕ) :
    invPower t (e-((Rotations.Succinct.splitAt e)+10)) ≤ arcThreshold t e ^ 2 := by
  rw [arcThreshold,sq,invPower_mul]
  exact invPower_mono big (by omega)

theorem adaptive_gain (big : 6000001 ≤ t) (lo : 2114045 ≤ e)
    (h : invPower t (e-((Rotations.Succinct.splitAt e)+10)) ≤ 1-r) (b : 1/100 ≤ r)
    (v : s ≤ r^2 + 2*invPower t (e-((Rotations.Succinct.splitAt e)+3))) :
    (1+1/200)*(1-r) ≤ 1-s := by
  have d := invPower_gain big (by unfold Rotations.Succinct.splitAt; split <;> omega : e-((Rotations.Succinct.splitAt e)+10) < e-((Rotations.Succinct.splitAt e)+3)) (by norm_num : (400:ℝ) ≤ 6000001)
  have p := (invPower_pos big _).le.trans h
  linarith only [h,v,d,mul_le_mul_of_nonneg_right b p]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Every word used to resolve the initial trace gap fits before the first long interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem span_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ openingSpan t q := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := opening_wide_twelve big q (Nat.zero_le _)
  omega

theorem opening_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20200) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem span_room (big : 6000001 ≤ t) (q : ℕ) :
    t^450000001*openingSpan t q ≤ orbitLength t q (t^465250) := by
  have p : 0 < t := by omega
  have poly := opening_poly big (by decide : 450461204 ≤ (6000001:ℕ)^2)
  have room : t^20200+1+(5*t^462342+t^20200)+(1+t^465201) ≤ 5*t^465250+t^20200 := by
    have a := Nat.pow_le_pow_right p (by decide : 20200 ≤ 465201)
    have b := Nat.pow_le_pow_right p (by decide : 462342 ≤ 465201)
    have c : 8*t^465201 ≤ t^465250 :=
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
      ((pow_succ' t 465201).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
    have r : 1 ≤ t^465201 := Nat.one_le_pow _ _ p
    omega
  rw [openingSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^450461204*2)*2^(5*t^462342+t^20200)*(2*2^(t^465201)))*(q+1) := by
        rw [show 450461204 = 450000001+461203 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20200)*2)*2^(5*t^462342+t^20200)*(2*2^(t^465201)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An error allowance depending on the block dimension, used only for the first moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

open scoped commutatorElement

theorem Design.precise (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) :
    ∃ U ∈ (relatives s₀ R)^(2*q),
      ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ 2*invPower t (e-((Rotations.Succinct.splitAt e)+3)) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  have hi : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have rk : dR Q ≤ power t (Rotations.Succinct.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have allowance := rank_allowance (s := (2*(Rotations.Succinct.splitAt e)+1)-e) big hi rk (dR_nonneg Q) (by omega)
  have lo : 2114045 ≤ e := le_trans (by decide) scale.lo
  have top := scale.hi
  have hr := scale.remaining
  rw [scale.split_eq] at hr
  have ab := relaxed_errors (h := 0) (l := e-((Rotations.Succinct.splitAt e)+3)) big p.dim d.moments d.sym
    p.units (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
    (by rw [pow_zero]; exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
    hi allowance (by unfold Rotations.Succinct.splitAt; split <;> omega)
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
      bias J W ≤ (bias J V)^2 + 2*invPower t (e-((Rotations.Succinct.splitAt e)+3)) := by
  obtain ⟨U,u,h⟩ := d.precise scale p v
  have sqr : SquaresBias 0 (2*invPower t (e-((Rotations.Succinct.splitAt e)+3))) J V ⁅V,U⁆ :=
    ⟨h,fun l => False.elim (high.not_ge l),fun _ => by simp [Disc.Light]⟩
  refine ⟨_,word_commutator (relatives_inv _ _) v u,?_,sqr.upper⟩
  have lo : 2114045 ≤ e := le_trans (by decide) scale.lo
  linarith only [sqr.real,pow_le_pow_left₀ (by norm_num) high.le 2,
    invPower_tiny big (by decide : 1 ≤ 100),invPower_tiny big (by unfold Rotations.Succinct.splitAt; split <;> omega : 1 ≤ e-((Rotations.Succinct.splitAt e)+3))]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
