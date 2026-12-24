/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndBridgeStart
public import PowerGap.TightEndJetRoom
public import PowerGap.TightEndKernelFlip
public import PowerGap.TightEndKernelLoss
public import PowerGap.TightEndOpeningOrbit
public import PowerGap.TightEndPhaseAverage
public import PowerGap.TightEndScoreOdds
public import PowerGap.TightEndScoreRoom
public import PowerGap.TightEndScoreRows

/-! The first coordinate identifies each pair after coarse rounding, and the score only uses the projected estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {σ : ℝ}
variable {a b c : Finset (Rot E)}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}

theorem arc_bucket [Nontrivial E] (far : Apart a σ) (fine : 2*δ ≤ σ)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤
      rayScore P ((bucket a g Z).image Prod.fst) + rayScore P a/20000 + 4*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact (cl x (sub e)).1
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ne : (bucket a g Z).Nonempty := ⟨x,w⟩
  have start : a.Nonempty := ⟨x.1,(mem_product.mp (sub w)).1⟩
  have q := ray_flat (ne.image Prod.fst) P Z small mix
  rw [expect_image inj] at q
  have u (i) (y : i ∈ bucket a g Z) :
      rayTest P a U i ≤ rayFlatTest P a U Z i.1 + 4*ε := by
    have b := (cl i (sub y)).2
    rw [(mem_filter.mp y).2] at b
    exact arc_round P start b
  refine (expect_le_expect (s := bucket a g Z) u).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The fibre estimate with separate error tolerances for injectivity and for the score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {σ : ℝ}
variable {a b c : Finset (Rot E)}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}

theorem arc_ascent [Nontrivial E] {G K : ℕ} (h : a.Nonempty) (far : Apart a σ)
    (fine : 2*δ ≤ σ) (ep : 0 < ε)
    (start : 10^6*ε ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 +
      ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P b := by
  have trial := ray_cross_bound h P small ((le_add_of_nonneg_right (sq_nonneg _)).trans mix)
  have cell := arc_bucket far fine small ((le_add_of_nonneg_left (sq_nonneg _)).trans mix) cl
  let y := (2-1/15000)*rayScore P a
  have yp : 0 ≤ y := by unfold y;linarith only [ep,start]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, rayTest P a U x := by
    unfold y
    linarith only [ep,start,pay,trial]
  have bound (Z : Rot E) (_ : Z ∈ c) (ne : (bucket a g Z).Nonempty) :
      (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤ 10 := by
    have n := (ray_score_le P _).trans (meanScore_le (ne.image Prod.fst))
    have l := (ray_score_le P _).trans (meanScore_le h)
    exact ((cell Z).2.2 ne).trans (by linarith only [n,l,start])
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp bound m
  obtain ⟨sub,card,ub⟩ := cell Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp,start,ep]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Conditional means on coarse conjugacy representatives. -/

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

theorem Design.arc_step (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card)
    (start : 10^6*invPower t 2093799 ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := ray_middle p d eq (rayMean_small P ne) (rayMean_image P a)
  obtain ⟨g,into,cl⟩ := o.round big (Ready.has_one p) (relatives_inv _ _) hu sub ne
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact arc_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (arc_fine big) (invPower_pos big _)
    start small m cl into (by positivity) b' (ascent_pay big k)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A trace lower bound seeds the projected score. The loss requires only first-power accuracy in the trace. -/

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
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Repeat the projected step until the desired threshold, using the same set of centers at every step. -/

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
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

variable {a b c : Finset (Rot E)} {j k n e b₀ r ℓ : ℕ}

theorem ray_start_cost (big : 6000001 ≤ t) (fit : b₀+b₀+3 ≤ 2093799) :
    10^6 * invPower t 2093799 ≤ invPower t (b₀+b₀+1) := by
  rw [show (10:ℝ)^6 = 1000*1000 by norm_num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (invPower_gain big
    (by omega : b₀+b₀+2 < 2093799) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (invPower_gain big (by omega) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Grow the projected mean from either sign of the trace, using coarse labels. -/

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
    (fit : b₀+b₀+3 ≤ 2093799) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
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
    (fit : b₀+b₀+3 ≤ 2093799) (hi : invPower t b₀ ≤ |tau (rotMean b)|)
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first interval may pay a larger mean exponent. A Ramsey argument returns the gain as a new trace. -/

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

def bridgeIndex (e v : ℕ) := max (openIndex e) (min (v-2) 461500)
def bridgeGain (e v : ℕ) := 2*v+5-bridgeIndex e v

theorem bridge_last (e : ℕ) :
    min (2*e+55) 5095005 ≤ e+windowPrice (openIndex e) (openIndex e+2)+490501 := by
  unfold windowPrice openIndex
  omega

theorem bridge_screen_fee (lo : openIndex e+2 < v) (top : v ≤ 452516)
    (short : ¬ min (2*e+55) 5095005 ≤ e+windowPrice (bridgeIndex e v) v+490501) :
    e ≤ 2528000+2*v ∧ e-2*v+40+4 ≤ windowPrice (bridgeIndex e v) v-1+490501 := by
  unfold windowPrice bridgeIndex at *
  omega

theorem bridge_charge (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : openIndex e+2 ≤ v) (top : v ≤ 452516) :
    charges t (2*(d*t^(windowPrice (bridgeIndex e v) v))) (rounds t (bridgeGain e v))
        ≤ d*t^2094799 := by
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
    (lo : openIndex e+2 < v) (sharp : 2*v+2094999 ≤ e+34) (start : OpeningWord t v J W)
    (fit : nextOpening t n ≤ t^490502) :
    ∃ W' ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W' := by
  let := Ready.nontrivial p
  have top := start.hi
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have first : n+t^490501 ≤ t^490502 := by unfold nextOpening at fit; omega
  by_contra bad
  have fee (a : Finset (Rot E)) (m : Mesh J ((relatives S R)^orbitLength t q (n+t^490501)) a) :
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice (bridgeIndex e v) v-1)*t^490501) := by
    by_cases ok : min (2*e+55) 5095005 ≤ e+windowPrice (bridgeIndex e v) v+490501
    · have room := first.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 490502 ≤ 493650))
      exact d.terminal_crude p scale ok room m
    obtain ⟨small,pay⟩ := bridge_screen_fee lo top ok
    refine (Ready.terminal_screen p scale none fit lo top sharp small bad m).trans ?_
    rw [mul_assoc,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) pay))
  obtain ⟨j,step,b,c,o,thin,card,y⟩ := d.preliminary scale p none w lo.le sharp start first
    (by unfold bridgeIndex; omega) (by unfold bridgeIndex; omega)
    (by unfold bridgeIndex; omega) fee
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.TightEnd.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.TightEnd.splitAt e)+(v+4) < e := by have := window_split scale.lo; omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  have high : openIndex e+1 ≤ bridgeIndex e v := le_trans (by omega : openIndex e+1 ≤ min (v-2) 461500) (le_max_right _ _)
  have base : 3 ≤ bridgeIndex e v := by omega
  have limit : bridgeIndex e v ≤ 461500 := by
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Iterate preliminary intervals until the original mean threshold is within budget. -/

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

theorem first_fits (big : 6000001 ≤ t) (p : v ≤ 452516) :
    0+(2*v+1)*t^490501 ≤ t^490502 := by
  rw [zero_add,pow_succ' t 490501]
  exact Nat.mul_le_mul_right _ (by omega)

theorem next_fits {r : ℕ} (le : r < v)
    (fit : n+(2*v+1)*t^490501 ≤ t^490502) :
    nextOpening t n+(2*r+1)*t^490501 ≤ t^490502 := by
  unfold nextOpening
  rw [add_assoc,← add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2+(2*r+1) ≤ 2*v+1)) _).trans fit

theorem Design.least_opening (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ n, n+t^490501 ≤ t^490502 ∧ ∃ W ∈ (relatives S R)^orbitLength t q n,
      2*(openIndex e+2)+2094999 ≤ e+34 ∧ OpeningWord t (openIndex e+2) J W := by
  let good (v : ℕ) := openIndex e+2 ≤ v ∧ 2*v+2094999 ≤ e+34 ∧
    ∃ n, n+(2*v+1)*t^490501 ≤ t^490502 ∧
      ∃ W ∈ (relatives S R)^orbitLength t q n, OpeningWord t v J W
  have ex : ∃ v, good v := by
    obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
    exact ⟨v,lo,sharp,0,first_fits big start.hi,W,w,start⟩
  let u := Nat.find ex
  obtain ⟨lo,sharp,z,fit,W,w,start⟩ : good u := Nat.find_spec ex
  rcases lo.eq_or_lt with eq|hi
  · have a := Nat.le_mul_of_pos_left (t^490501) (Nat.succ_pos (2*u))
    rw [eq]
    exact ⟨z,(Nat.add_le_add_left a _).trans fit,W,w,sharp,start⟩
  have cap : nextOpening t z ≤ t^490502 := by
    unfold nextOpening
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*u+1)) _).trans fit
  obtain ⟨Y,y,r,l,h,s⟩ := d.preliminary_advance scale p none w hi sharp start cap
  have gr : good r := ⟨l,by omega,_,next_fits h fit,Y,y,s⟩
  exact (h.not_ge (Nat.find_min' ex gr)).elim

theorem Design.second_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 452516 ∧ 2*v+2094999 ≤ e+34 ∧ ∃ j < t^490502, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  obtain ⟨z,fit,W,w,sharp,start⟩ := d.least_opening scale p none
  have room := fit.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 490502 ≤ 493650))
  obtain ⟨j,step,b,c,o,_,card,y⟩ := d.preliminary scale p none w le_rfl sharp start
    fit le_rfl (by omega) (by omega) (fun _ => d.terminal_crude p scale (bridge_last e) room)
  exact ⟨_,le_rfl,start.hi,sharp,j,step.trans_le fit,b,c,o,card,y⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The filtered conjugacy window, paying once for a coarse mesh and once for its fibres. -/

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
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_window_room (low : 2094995 ≤ e) (h : ¬ 2507500 ≤ e)
    (sharp : 2*l ≤ max 2016 (2*((min e 3000001-2507500)/3)+16)) :
    Rotations.TightEnd.splitAt e + 25 + (l+2)+(l+2) < e := by
  have a : 2*l ≤ 2016 := by omega
  clear sharp h
  rw [splitAt_eq]
  omega

theorem Ready.arc_generic_count (arc : ArcScale t e (finrank ℝ E)) (_small : l ≤ 1008)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (jw : j ≤ n) (dim : ((Rotations.TightEnd.splitAt e)+25)+(l+2)+(l+2) < e)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j)
    (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2)
    (rk : finrank ℝ H ≤ finrank ℝ E*t^(2094299-l))
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^((2094399-(l+l+l))+4+1))*b.card := by
  let := Ready.nontrivial p
  refine Ready.mesh_count p arc jw none dim (by omega) pos len z' g v ?_
  intro B F safe thin moved
  exact SafeFamily.projected safe big arc p.units none thin fit (by omega) (by omega)
    (by omega) (by omega) cut rk moved

theorem Ready.arc_gap_count (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (sharp : 2*l ≤ max 2016 (2*((min e 3000001-2507500)/3)+16)) (jw : j ≤ n)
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
  by_cases high : 2507500 ≤ e
  · have top := scale.hi
    obtain ⟨fund,par⟩ := ordinary_payment pilot big scale p.dim high lo (by omega) (by omega)
    exact Ready.high_gap p fund par (window_edge scale (by omega) (by omega))
      jw none z' (Disc.Light.allowance light) g v
  have len : t^(powerLength t (finrank ℝ E)) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega) ((powerLength_hi _ _).trans
      ((by decide : 493000 ≤ 2094995).trans scale.lo))).trans scale.lower
  refine le_trans (Ready.arc_generic_count arc (by omega) p fit lo jw (gap_window_room scale.lo high sharp) none z'
    (pow_pos (by omega) _) len u.2.2 (orbit_projected_rank big arc (by omega) fit sharp u) g v) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold gapCharge; omega))))

theorem Design.arc_gap_window (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 5095005 ≤ 2507400+2094499+r)
    (fit : l+2 ≤ 311557) (lo : 20 ≤ l) (sharp : 2*l ≤ max 2016 (2*((min e 3000001-2507500)/3)+16))
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q (z+t^r)) J)
    (room : z+t^r ≤ t^493650) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge l)))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have lower := reserveLevel p scale
  have pay : min (2*e+55) 5095005 ≤ e+gapCharge l+r := by unfold gapCharge; omega
  obtain ⟨H,u⟩ := seed.cut big scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.arc_window p scale pay
    (by unfold gapCharge; omega) z room none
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
  refine ⟨j,zj,jw,b,c,⟨step,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A trace exponent governs the cost of the comparison, the number of conditioning steps and the accuracy of the score calculation. -/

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

theorem gap_cost (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d)
    (lo : 400 < b₀) (hi : b₀ ≤ 623116) (step : n ≤ rounds t (gapGain b₀)) :
    charges t (2*(d*t^(gapCharge (gapIndex b₀)))) n+20*d ≤ d*t^2094809 := by
  apply charge_budget (z := gapGain b₀+200) big dp _ _ step
  all_goals simp only [gapGain, gapCharge, gapIndex]; omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Either outcome of the alternating graph argument contradicts a gap on the enlarged window. -/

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
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_threshold_room (rank : 2094979+(l+l) ≤ e+1) (level : 20 ≤ l)
    (sharp : 2*l ≤ max 2016 (2*((min e 3000001-2507500)/3)+16)) :
    2*l+220+Rotations.TightEnd.splitAt e ≤ e := by
  have a : 2*Rotations.TightEnd.splitAt e ≤ e + 2092004 := by rw [splitAt_eq]; omega
  have h : Rotations.TightEnd.splitAt e ≤ 2545700 := by rw [splitAt_eq]; omega
  omega

theorem gap_conflict (big : 6000001 ≤ t) (rank : 2094979+(l+l) ≤ e+1) (sharp : 2*l ≤ max 2016 (2*((min e 3000001-2507500)/3)+16))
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
end BGT.Gap.Power.Rotations.TightEnd
end
