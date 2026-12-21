/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PowerGap.FixedScales
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterJointCluster
public import PowerGap.ShorterNearScalar
public import PowerGap.ShorterRecordBounds
public import PowerGap.ShorterSquareCount

/-! Refine a coarser net once at the lower dimension. The bound works even if the original separation already exceeds the coarse radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

theorem square_refine (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r)
    (u : ∀ X ∈ a, separation X U ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply square_count units p small sn fit
  · intro Z z
    obtain ⟨V,v,rfl⟩ := mem_image.mp z
    rw [show f V=U⁻¹*V from rfl,relative_norm]
    exact (op_le_separation V U).trans ((mul_le_mul_of_nonneg_left
      (u _ v) (sqrt_nonneg _)).trans radius)
  · intro X x Y y ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    refine low.trans_lt (lt_of_lt_of_le ?_ (separation_le _ _))
    unfold f
    rw [separation_left]
    exact ap V v W w (fun e => ne (congrArg f e))
  intro X x Y y ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp x
  obtain ⟨W,w,rfl⟩ := mem_image.mp y
  have h : (f V)⁻¹*f W = V⁻¹*W := by unfold f; group
  rw [h]
  apply pair _ v _ w (fun e => ne (congrArg f e))
  rw [two_mul]
  exact (separation_tri V U W).trans (add_le_add (u _ v)
    ((separation_symm _ _).le.trans (u _ w)))

theorem square_net (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r) (cp : 0 ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    ∃ b ⊆ a, Apart b (max δ c) ∧
      a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a cp
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun U u V v ne => max_lt (ap U (n.subset u) V (n.subset v) ne)
    (n.apart U u V v ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ u).1) _ ?_
  intro X _
  apply square_refine (U := X) units (ap.restrict (filter_subset _ _)) sn fit low p small radius
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  intro Y y Z z
  exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Refine an assigned net at a fixed length. The coarse net only needs to cover, with no assumption of maximum cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


set_option exponentiation.threshold 25000000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

def squareFee (t w d : ℕ) := t^52*((4*w)^2+4*d)

theorem Design.fine_compare (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^695650)
    (coarse : Net ((relatives S R)^orbitLength t q j) (fixedR t) a)
    (fine : Net ((relatives S R)^orbitLength t q j) (fixedFine t) b) :
    b.card ≤ 2^(squareFee t (finrank ℝ Q) (finrank ℝ E))*a.card := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 3000001 := Nat.cast_le.mpr p.dim
  obtain ⟨_,sm,rad⟩ := fixed_columns big (dR_nonneg E) ed
  obtain ⟨fit,low⟩ := fixed_record big (dR_nonneg E) ed
  obtain ⟨f,h⟩ := coarse.assign
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ (fine.subset u)).1) _ ?_
  intro X _
  apply square_refine (U := X) p.units (fine.apart.restrict (filter_subset _ _))
    (inv_pos.mpr (tower_pos _ _)) fit low (inv_nonneg.mpr (tower_pos _ _).le) sm rad
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ (fine.subset v)).2
  intro Y y Z z ne near
  have u := (mem_filter.mp y).1
  have v := (mem_filter.mp z).1
  exact d.pulse_pairs scale p step (fine.subset u) (fine.subset v)
    (fine.apart Y u Z v ne) near

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single square-dimensional refinement after the telescoping step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem square_fee (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    squareFee t w d ≤ d*t^(k-1) := by
  have tp : 0 < t := by omega
  have a : t^52*w^2 ≤ d*t^(k-2) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rk 2)).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ rank)
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  have b : d*t^52 ≤ d*t^(k-2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by omega))
  have v : squareFee t w d = 16*(t^52*w^2) + 4*(d*t^52) := by unfold squareFee; ring
  rw [v,show k-1=k-2+1 by omega,pow_succ' t (k-2),mul_left_comm d t]
  exact (show 16*(t^52*w^2)+4*(d*t^52) ≤ 20*(d*t^(k-2)) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem square_step (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    2^(squareFee t w d) * 2^(d*t^(k-1)) ≤ 2^(d*t^k) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.add_le_add_right (square_fee big rk rank room low) _).trans
  rw [← two_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (k-1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! First telescope at one scale. Pay for just one finer record at the selected longer length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


set_option exponentiation.threshold 25000000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

variable {w k : ℕ}

theorem fixed_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 695925)⁻¹) (step : j ≤ t^695650) :
    adjustedWidth t i h (orbitLength t q j) ≤ fixedR t := by
  have r : tower t 695925 ≤ ((↑(2^(t^2309975):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 695925 ≤ 2309975)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 39 ≤ 695810))).trans (fixed_floor big _ (by omega)))


theorem Design.fixed_window (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : 5313004+1 ≤ e+k+w)
    (square : 2*(splitSize t (finrank ℝ E))+54 ≤ e+k) (low : 54 ≤ k) (_ww : w ≤ 695650)
    (z : ℕ) (room : z+t^w ≤ t^695650) :
    ∃ j, z ≤ j ∧ j < z+t^w ∧ ∃ a c : Finset (Rot E),
      Net ((relatives S R)^orbitLength t q j) (fixedR t) a ∧
      Net ((relatives S R)^(32*orbitLength t q j)) (fixedFine t) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  have u (j : ℕ) := rot_net ((relatives S R)^orbitLength t q j)
    (show 0 ≤ fixedR t from (dyadic_pos _ _).le)
  choose f hf using u
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have h : t^5313004 ≤ finrank ℝ E*t^(k-1)*t^w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale.lower))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have cost : (f (z+t^w)).card ≤ 2^(finrank ℝ E*t^(k-1)*t^w) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
    refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
    intro U x V y uv
    exact (fixed_margin big p.index p.stage d.error room).trans_lt
      (((hf _).apart U x V y uv).trans_le (separation_le U V))
  obtain ⟨m,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^w) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  obtain ⟨b,net⟩ := rot_net ((relatives S R)^orbitLength t q (z+m+1))
    (show 0 ≤ fixedFine t from (dyadic_pos _ _).le)
  refine ⟨z+m,by omega,by omega,f (z+m),b,hf _,by rw [← orbit_succ]; exact net,?_⟩
  rw [← add_assoc] at c
  refine (d.fine_compare scale p (by omega) (hf _) net).trans ?_
  apply (Nat.mul_le_mul_left _ c).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (square_step big d.rank scale.lower (by omega) low)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The terminal ascent uses one unfiltered covering of an almost fixed subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


set_option exponentiation.threshold 25000000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

open TensorProduct
variable {W : Rot E} {H : Submodule ℝ (E ⊗[ℝ] E)}

theorem fixed_fit (big : 6000001 ≤ t) :
    1+fixedR t/8 ≤ 2^(t^40)*(fixedR t/8) := by
  have m : 9*tower t 39 ≤ tower t 40 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 39 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 40 * fixedR t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_floor big _ (show t^32 ≤ t^32+1 by omega)) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : fixedR t ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

theorem fixed_rank_bound {d : ℕ} (big : 6000001 ≤ t) (scale : BlockScale t d e) (top : e < 3000002) :
    t^40*(8*t^(2*e+2-powerLength t d)) ≤ d*t^2307999 := by
  have g := projected_band big top scale.lower
  rw [Nat.mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega :
      40+(2*e+2-powerLength t (d))+1 ≤ e+2307999))
      ((pow_add t e 2307999).le.trans (Nat.mul_le_mul_right _ scale.lower))))

omit [DecidableEq (Rot E)] in
theorem orbit_bound {r δ : ℝ} {l L : ℕ} [Nontrivial E]
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2) (lp : 0 < L)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*((L:ℝ)*δ) ≤ r)
    (h : Apart a r) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ δ) :
    a.card ≤ 2^(l*finrank ℝ H) := by
  refine almost_fixed_count (f := fun V => point (U⁻¹ * V))
    (P := H) (adAverage_bound W L) cut p fit room
    (fun V _ => (point_unit (U⁻¹*V)).le) ?_ ?_
  · intro V hv
    exact ad_motion lp ((turn_relative U V W).le.trans (v V hv))
  · intro V hv Z hz ne
    change r < separation (U⁻¹*V) (U⁻¹*Z)
    rw [separation_left]
    exact h V hv Z hz ne

omit [DecidableEq (Rot E)] in
theorem SparseAd.fixed_cell [Nontrivial E] (big : 6000001 ≤ t) (w : SparseAd t e W H)
    (scale : BlockScale t (finrank ℝ E) e) (top : e < 3000002)
    (h : Apart a (fixedR t)) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ fixedS t) :
    a.card ≤ 2^(finrank ℝ E*t^2307999) := by
  exact (orbit_bound w.2.2 (pow_pos (by omega : 0 < t) _) (show 0 < fixedR t from dyadic_pos _ _) (fixed_fit big)
    (inter_room big (t^32) (finrank ℝ E)) h U v).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ w.2.1).trans (fixed_rank_bound big scale top)))

theorem SparseAd.fixed_orbit [Nontrivial E] (big : 6000001 ≤ t)
    (scale : BlockScale t (finrank ℝ E) e) (top : e < 3000002) (apart : Apart a (fixedR t)) (main : SparseAd t e W H)
    (net : Net (a.image (turn W)) (fixedS t) b) :
    a.card ≤ 2^(finrank ℝ E*t^2307999)*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply main.fixed_cell big scale top (apart.restrict (filter_subset _ _)) U
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A separated family of words and a net at a longer word length and finer resolution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

omit [FiniteDimensional ℝ E] in
theorem turn_word (sym : D⁻¹ = D) (w : W ∈ D^m) (u : U ∈ D^n) :
    turn W U ∈ D^(n+m+n) := by
  rw [turn,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul u w) (word_inv sym u)

structure LargeOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^695650
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (fixedS t)
  net : Net (D^(32*orbitLength t q j)) (fixedFine t) c
  nonempty : 1 ∈ D → b.Nonempty

theorem length_mono (t q : ℕ) {z j : ℕ} (le : z ≤ j) :
    orbitLength t q z ≤ orbitLength t q j := by
  unfold orbitLength
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Separate the last orbit, using a supplementary argument in large dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

theorem final_split_square (e : ℕ) (lo : 2312995 ≤ e) :
    2*(Rotations.Shorter.splitAt e)+54 ≤ e+2307999 := by
  rw [splitAt_eq]
  omega

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 5313005 ≤ 2309800+2307999+r)
    (room : z+t^r ≤ t^695649) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^2307999))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have room0 : z+t^r ≤ t^695650 := room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ww : r ≤ 695650 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room0)
  have el := reserveLevel p scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 2307999) (by omega) (by rw [scale.split_eq]; exact final_split_square e el) (by decide) ww z room0
  have r' := length_mono t q zj
  have l := jw.trans_le room0
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y : a.card ≤ 2^(finrank ℝ E*t^2307999)*b.card := by
    exact u.fixed_orbit big scale (by have := scale.hi; omega) g.apart n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,b,c,⟨l,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Cesàro averaging of twisted powers gives a sharp inverse-length error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

def twistAverage (X : E →L[ℝ] E) (H : ℕ) := (H:ℝ)⁻¹ • ∑ i ∈ range H, X^i

omit [FiniteDimensional ℝ E] in
theorem twist_error (X : E →L[ℝ] E) (H : ℕ) (le : ‖X‖ ≤ 1) :
    ‖(X-1)*twistAverage X H‖ ≤ 2/H := by
  rw [twistAverage,mul_smul_comm,mul_geom_sum,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have h : ‖X^H‖ ≤ 1 := by
    induction H with
    | zero => rw [pow_zero]; exact n
    | succ i ih =>
      rw [pow_succ]; exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) le).trans ih)
  exact (norm_sub_le _ _).trans ((add_le_add h n).trans_eq (by norm_num))

theorem frame_sum_bound (f : ℕ → E →L[ℝ] E) (H : ℕ) (b : ℝ)
    (h : ∀ j < H, ‖frame (f j)‖ ≤ b) :
    ‖frame (∑ j ∈ range H, f j)‖ ≤ H*b := by
  induction H with
  | zero =>
    have z : frame (0:E →L[ℝ] E) = 0 := by
      simpa only [sub_self] using frame_sub (0:E →L[ℝ] E) 0
    simp [z]
  | succ H ih =>
    have e (X Y : E →L[ℝ] E) : frame (X+Y) = frame X+frame Y := by
      rw [frame,vec_add,smul_add]; rfl
    rw [sum_range_succ,e,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (fun j hj => h j (by omega))) (h H (by omega)))

theorem twist_close (X : E →L[ℝ] E) (pos : 0 < H) (b : ℝ)
    (h : ∀ j < H, ‖frame (X^j - 1)‖ ≤ b) :
    ‖frame (twistAverage X H-1)‖ ≤ b := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast pos
  have q := frame_sum_bound (fun i => X^i-1) H b h
  have a : twistAverage X H - 1 = (H:ℝ)⁻¹ • ∑ i ∈ range H, (X^i-1) := by
    rw [twistAverage,sum_sub_distrib,sum_const,card_range,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hp.ne']
  rw [a,frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),inv_mul_le_iff₀ hp]
  exact q

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Quantitative phase estimates on a single branch of the exponential. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε x y : ℝ} {z w : ℂ}

def unitPhase (x : ℝ) := Complex.exp (Complex.I * x)

theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

theorem unitPhase_nz (x : ℝ) : unitPhase x ≠ 0 :=
  Complex.exp_ne_zero _

theorem unitPhase_zero : unitPhase 0 = 1 := by simp [unitPhase]

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  rw [unitPhase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem unitPhase_sub (x y : ℝ) : unitPhase (x-y) = unitPhase x / unitPhase y := by
  rw [unitPhase,Complex.ofReal_sub,mul_sub,Complex.exp_sub]
  rfl

theorem unitPhase_nat (n : ℕ) (x : ℝ) : unitPhase (n*x) = unitPhase x ^ n := by
  unfold unitPhase
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_nat_mul]

theorem unitPhase_arg (z : ℂ) : (‖z‖:ℂ) * unitPhase z.arg = z := by
  rw [unitPhase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_of_unit (e : ‖z‖ = 1) : unitPhase z.arg = z := by
  simpa [e] using unitPhase_arg z

theorem unitPhase_arc (r : |x| ≤ π) :
    |x| ≤ 2 * ‖unitPhase x - 1‖ := by
  have h := Real.mul_abs_le_abs_sin (x := x/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right r (by norm_num))
  have b : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  have y := (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at y
  rw [unitPhase,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [y]

theorem unitPhase_lip (x y : ℝ) : ‖unitPhase x-unitPhase y‖ ≤ |x-y| := by
  have q := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)
  rw [Real.norm_eq_abs] at q
  change ‖unitPhase (x-y)-1‖ ≤ _ at q
  rwa [unitPhase_sub,div_sub_one (unitPhase_nz y),norm_div,unitPhase_norm,div_one] at q

theorem unitPhase_error (z : ℂ) : ‖z - unitPhase z.arg‖ = |‖z‖-1| := by
  have e : z - unitPhase z.arg = ((‖z‖-1:ℝ):ℂ) * unitPhase z.arg := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,unitPhase_arg]
  rw [e,norm_mul,unitPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Lifting a nearly multiplicative phase on a finite interval to a nearly additive real path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

structure PhasePath (H : ℕ) (ε : ℝ) (w : ℕ → ℂ) : Prop where
  unit : ∀ j, ‖w j‖ = 1
  start : w 0 = 1
  eps : 0 ≤ ε
  tiny : ε ≤ 1/10
  mul : ∀ i j, i+j ≤ H → ‖w (i+j) - w i*w j‖ ≤ ε

def phaseError (w : ℕ → ℂ) (j : ℕ) : ℝ := (w (j+1)/(w j*w 1)).arg

def phaseSum (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((w 1).arg + phaseError w i)

theorem PhasePath.nz (p : PhasePath H ε w) (j : ℕ) : w j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [p.unit]; norm_num)

theorem PhasePath.error (p : PhasePath H ε w) (small : j+1 ≤ H) :
    |phaseError w j| ≤ 2*ε := by
  apply (unitPhase_arc (Complex.abs_arg_le_pi _)).trans
  have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
  rw [unitPhase_of_unit q,div_sub_one (mul_ne_zero (p.nz j) (p.nz 1)),
    norm_div,norm_mul,p.unit,p.unit,one_mul,div_one]
  exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

theorem PhasePath.lift (p : PhasePath H ε w) (j : ℕ) :
    unitPhase (phaseSum w j) = w j := by
  induction j with
  | zero => simp [phaseSum,unitPhase_zero,p.start]
  | succ j ih =>
    have e : phaseSum w (j+1) = phaseSum w j + ((w 1).arg+phaseError w j) :=
      sum_range_succ _ _
    have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
    rw [e,unitPhase_add,ih,unitPhase_add,phaseError,unitPhase_of_unit q,
      unitPhase_of_unit (p.unit 1),← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (p.nz j) (p.nz 1))]

theorem PhasePath.approx_add (p : PhasePath H ε w) (small : j+k ≤ H) :
    |phaseSum w (j+k)-(phaseSum w j+phaseSum w k)| ≤ 2*ε := by
  induction k with
  | zero => simp [phaseSum,p.eps]
  | succ k ih =>
    have s := ih (by omega)
    have u := p.error (j := j+k) (by omega)
    have v := p.error (j := k) (by omega)
    have e (i : ℕ) : phaseSum w (i+1) = phaseSum w i + ((w 1).arg+phaseError w i) :=
      sum_range_succ _ _
    have r : |phaseSum w (j+(k+1))-(phaseSum w j+phaseSum w (k+1))| ≤ π := by
      rw [← Nat.add_assoc,e,e k]
      rw [abs_le] at s u v ⊢
      constructor <;> linarith only [s,u,v,p.tiny,Real.two_le_pi]
    apply (unitPhase_arc r).trans
    rw [unitPhase_sub,unitPhase_add,p.lift,p.lift,p.lift,
      div_sub_one (mul_ne_zero (p.nz _) (p.nz _)),norm_div,norm_mul,
      p.unit,p.unit,one_mul,div_one]
    exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Summing a single difference in both orders gives a uniform character approximation with no factor of the interval length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

theorem almost_linear (f : ℕ → ℝ) (pos : 0 < H) (le : j ≤ H)
    (nn : 0 ≤ ε) (ap : ∀ i k, i+k ≤ 2*H → |f (i+k) - (f i+f k)| ≤ ε) :
    |f j - j * (f H / H)| ≤ 2*ε := by
  have g (i k : ℕ) (a : i ≤ H) (b : k ≤ H) :
      |(∑ l ∈ range k, f (i+l)) - (k * f i + ∑ l ∈ range k, f l)| ≤ k*ε := by
    have u := sum_le_sum (s := range k) (fun l hl => ap i l (by
      have := mem_range.mp hl
      omega))
    rw [sum_const,card_range,nsmul_eq_mul] at u
    apply le_trans _ u
    have e := abs_sum_le_sum_abs (fun l => f (i+l) - (f i+f l)) (range k)
    rwa [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  have p := g j H le le_rfl
  have q := g H j le_rfl le
  rw [abs_le] at p q
  have e := sum_range_add f j H
  rw [Nat.add_comm j H,sum_range_add] at e
  have a : 0 < (H:ℝ) := by exact_mod_cast pos
  have r : (j:ℝ)*ε ≤ (H:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn
  apply le_of_mul_le_mul_right _ a
  rw [← abs_of_pos a,← abs_mul,abs_of_pos a,sub_mul,mul_assoc (j:ℝ),div_mul_cancel₀ _ a.ne',abs_le]
  constructor <;> linarith only [p,q,r,e]

theorem PhasePath.approx (p : PhasePath (2*H) ε w) (pos : 0 < H) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j ≤ H, ‖w j-z^j‖ ≤ 4*ε := by
  refine ⟨unitPhase (phaseSum w H/H),unitPhase_norm _,?_⟩
  intro j hj
  have h := almost_linear (phaseSum w) pos hj (by linarith [p.eps] : 0 ≤ 2*ε)
    (fun i k e => p.approx_add e)
  rw [← p.lift j,← unitPhase_nat j]
  exact (unitPhase_lip _ _).trans (h.trans (by linarith))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Real unit phases have no continuous freedom. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem real_unit_cases (a : ‖u‖ = 1) (b : u.im = 0) : u = 1 ∨ u = -1 := by
  have e : u = (u.re : ℂ) := by apply Complex.ext <;> simp [b]
  have f := a
  rw [e,Complex.norm_real,Real.norm_eq_abs] at f
  rcases abs_cases u.re with g|g
  · have r : u.re = 1 := by linarith
    rw [e,r,Complex.ofReal_one]
    exact Or.inl rfl
  · have r : u.re = -1 := by linarith
    rw [e,r,Complex.ofReal_neg,Complex.ofReal_one]
    exact Or.inr rfl

theorem real_unit_rigid (a : ‖u‖ = 1) (b : u.im = 0)
    (c : ‖v‖ = 1) (d : v.im = 0) (e : ‖u-v‖ ≤ 1/10) : u = v := by
  rcases real_unit_cases a b with rfl|rfl <;>
    rcases real_unit_cases c d with rfl|rfl
  · rfl
  · rw [sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rw [norm_sub_rev,sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rfl

theorem PhasePath.real (p : PhasePath H ε w) (r : ∀ j ≤ H, (w j).im = 0)
    (j : ℕ) (a : j ≤ H) : w j = w 1 ^ j := by
  induction j with
  | zero => simp [p.start]
  | succ j ih =>
    rw [pow_succ,← ih (by omega)]
    exact real_unit_rigid (p.unit _) (r _ a) (by simp [p.unit])
      (by simp [Complex.mul_im,r j (by omega),r 1 (by omega)]) ((p.mul _ _ a).trans p.tiny)

theorem unitPhase_real (a : u.im = 0) : (unitPhase u.arg).im = 0 := by
  by_cases nz : u = 0
  · simp [nz,unitPhase_zero]
  have h := congrArg Complex.im (unitPhase_arg u)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,a] at h
  exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr nz)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
