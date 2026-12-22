/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalCountingBlock
public import PowerGap.IntervalJetRoom
public import PowerGap.IntervalPhaseAverage
public import PowerGap.IntervalPowerSieve
public import PowerGap.IntervalSliceOrbit
public import PowerGap.IntervalSliceProjection
public import PowerGap.IntervalSmallInitial
public import PowerGap.IntervalTermFinish
public import PowerGap.IntervalTermPrice
public import PowerGap.PilotPrelude

/-! Smoothing simultaneously for the scalar errors and the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

theorem joint_scalar (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*s ∧
      (∀ V ∈ S, ∃ u, ‖(op V-scaleMatrix J u)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  let T : Set (E →L[ℝ] E) := {M | ∃ V ∈ S, ∃ u : ℂ,
    M = op V-scaleMatrix J u ∧ SliceNorm Qᗮ M w}
  have t : ActiveFamily T D m δ Qᗮ.starProjection := by
    rintro j l U k M ⟨V,v,u,rfl,f⟩
    obtain ⟨x,y⟩ := fit j l U k V v
    exact (rotated_restriction f a dim p (c j l U k) y).trans z
  have h : ‖vec (Qᗮ.starProjection-1)‖^2 ≤ 10*s :=
    (good_displacement Q).trans (by exact_mod_cast fee)
  obtain ⟨A,b,d,y,e⟩ := t.smooth (le_trans (by positivity) z) many
    Qᗮ.starProjection_norm_le h
  refine ⟨A,b,d,?_,e⟩
  intro V v
  obtain ⟨u,f⟩ := fit 0 (Nat.zero_le _) 1 (by simp) V v
  simp only [inv_one,one_mul,mul_one] at f
  exact ⟨u,y _ ⟨V,v,u,rfl,f⟩⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Cutting the averaged operator gives a common plane of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

set_option maxHeartbeats 80000 in
theorem scalar_plane (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, ScalarPlane D S J P s ε := by
  obtain ⟨A,b,f,w,t⟩ := joint_scalar (s := s) (Q := Q) (D := D) (S := S)
    (m := m) (w := w) (δ := δ) a dim fee p z c fit many
  exact cut_joint (s := s) (J := J) (D := D) (S := S) (δ := δ) (ε := ε) (A := A) (g := g)
    b f w t pos small low cut scale

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Accuracy budgets for one common subspace of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
theorem slice_smoothing_charge (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    3*(13*(tower t 318710)⁻¹) ≤ (tower t 310185)⁻¹ ∧
    4*(d:ℝ) < (↑(2^(t^310195):ℕ):ℝ)*((tower t 310185)⁻¹)^2 ∧
    (d:ℝ)*(tower t 12)⁻¹ ≤ 1/4 ∧
    cutError d (tower t 12)⁻¹ (tower t 310185)⁻¹ ≤ (tower t 310180)⁻¹ ∧
    (tower t 310185)⁻¹*((tower t 12)⁻¹)⁻¹*((tower t 12)⁻¹)⁻¹ ≤ (tower t 310180)⁻¹ := by
  have a := strong_dim big dim 6 (by decide)
  have p : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have b : 5*(d:ℝ) ≤ tower t 8 := tower_times big (tower_up big 6 (by decide)
    (by norm_num)) a (by decide) (by decide) p
  have e : (4:ℝ)*d ≤ tower t 8 := by linarith only [b,p]
  have g : (d:ℝ)^2*2 ≤ tower t 10 :=
    tower_times big (tower_steps big a (by decide : 6 < 8) (by omega) p)
      (tower_up big 6 (by decide) (by norm_num)) (by decide) (by decide) (by norm_num)
  unfold cutError
  rw [Nat.cast_pow,Nat.cast_ofNat,inv_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← mul_assoc,pow_one,mul_one] using
      slice_tower (f:=310185) (g:=318710) (k:=1) big
        (tower_up big _ (by decide) (by norm_num : (3:ℝ)*13 ≤ 80000))
        (tower_one _ _) zero_le_one (by decide) (by decide) (by omega)
  · rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
    refine lt_of_le_of_lt (tower_times big e
      (tower_raise big (by decide : 310185 < 310186) (by omega))
      (by decide : 8 < 310187) (by decide) (pow_nonneg (tower_pos _ _).le _)) ?_
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 310187 < 310195))
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num : (0:ℝ) < 4),
      one_mul,mul_comm]
    exact e.trans (tower_mono big (by decide))
  · have c := slice_tower (g:=310185) (f:=310180) (k:=1) big
      (g.trans (tower_mono big (by decide : 10 ≤ 12))) (le_refl (tower t 12))
      (tower_pos _ _).le (by decide) (by decide) (by omega)
    rw [pow_one] at c
    convert c using 1
    ring
  rw [mul_comm ((tower t 310185)⁻¹)]
  simpa only [pow_one] using
    slice_tower (g:=310185) (f:=310180) (k:=1) big
      (le_refl (tower t 12)) (le_refl (tower t 12)) (tower_pos _ _).le
      (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A common almost invariant subspace on which small words act nearly as scalars. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {D F : Finset (Rot E)}

theorem Design.slice_common (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5580015 ≤ 2*e) (step : j ≤ t^318650)
    {r : ℕ} (rr : r ≤ 32)
    (words : D ⊆ ((relatives S R)^orbitLength t q j)^r) (sub : F ⊆ D)
    (limit : ∀ V ∈ F, ‖offset V‖*(power t 18000000)^4 ≤ 1) :
    ∃ P : Submodule ℝ E, ScalarPlane D F J P (finrank ℝ Q) (tower t 310180)⁻¹ := by
  let := Ready.nontrivial p
  obtain ⟨a,b,c,u,v⟩ := slice_smoothing_charge big p.dim
  have rk := forbidden_rank J K Q
  have m := (d.slice_data scale p).dim
  refine scalar_plane (Q:=forbidden J K Q) p.units (by omega) (by omega)
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) a ?_ ?_ b
    (inv_pos.mpr (tower_pos _ _)) (inv_le_one_of_one_le₀ (tower_one _ _)) c u v
  · intro k _ U hu
    exact slice_central p.left words hu
  intro k km U hu V hv
  have w := slice_conj_charge (D:=(relatives S R)^orbitLength t q j) (F:=D)
    (r:=r) (m:=2^(t^310195)) (U:=U) (V:=V) (L:=k) (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) words km hu (sub hv)
  have t' := (mul_le_mul_of_nonneg_right (slice_offset_shift U V)
    (pow_nonneg (power_pos big _).le 4)).trans (limit V hv)
  have size := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2^(t^310195)+2^(t^310195)+1) rr) (4*t^318710)) 2)
  exact d.slice_word scale p high step (size.trans (slice_span_bound big)) w t'

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Enlarge the window for the outstanding word transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem terminal_shift (one : 1 ∈ D) :
    (((D^orbitLength t q j)^8)^(lastHorizon t)) ⊆
      (D^orbitLength t q (j+t^309240))^8 := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_subset_pow_right one
  unfold orbitLength lastHorizon
  rw [← Nat.mul_assoc _ 8,Nat.mul_right_comm _ 8,Nat.mul_right_comm _ (q+1),← pow_add]
  exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (q+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

set_option maxHeartbeats 120000 in
theorem Design.boundary_plane
    (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5580015 ≤ 2*e)
    (step : j+t^309240 ≤ t^318650) :
    let T := (relatives S R)^orbitLength t q j
    let L := (T^8)^(lastHorizon t)
    ∃ P : Submodule ℝ E, ScalarPlane L (termSmall L t) J P (finrank ℝ Q) (termE t 310180) := by
  intro T L
  have w : L ⊆ ((relatives S R)^orbitLength t q (j+t^309240))^8 :=
    terminal_shift (t:=t) (q:=q) (j:=j) (Ready.has_one p)
  exact d.slice_common (j:=j+t^309240) (D:=L) (F:=termSmall L t) scale p high step
    (by decide : 8 ≤ 32) w (filter_subset _ _) (termSmall_fit (D:=L) (u:=t) big)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

variable {r h : ℕ}
set_option maxHeartbeats 160000 in
theorem terminal_orbit_count [Nontrivial E]
    (size : TerminalSize t (finrank ℝ E) e h)
    (pilot : FastPilot t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (seed : W ∈ D)
    (light : Disc.AtLevel t 318000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (D^8)^(lastHorizon t), J*op Y = op Y*J)
    (pl : ScalarPlane ((D^8)^(lastHorizon t)) (termSmall ((D^8)^(lastHorizon t)) t)
      J P r (termE t 310180))
    (small : r ≤ t^h)
    (sub : b ⊆ D)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^2577999)*c.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply terminal_cell (u:=t) (C:=b.filter (fun V => f (turn W V) = turn W U)) (T:=D) (W:=W) (U:=U) (J:=J) (r:=r) (P:=P) size pilot base one sym seed light s centr pl small
    ((filter_subset _ _).trans sub) (apart.restrict (filter_subset _ _))
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

set_option maxHeartbeats 130000 in
theorem Design.terminal_orbit
    (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (pilot : FastPilot t)
    (size : TerminalSize t (finrank ℝ E) e (splitSize t (finrank ℝ E)))
    (step : j+t^309240 ≤ t^318650)
    (seed : W ∈ (relatives S R)^orbitLength t q j)
    (light : Disc.AtLevel t 318000 W)
    (sub : b ⊆ (relatives S R)^orbitLength t q j)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^2577999)*c.card := by
  classical
  let := Ready.nontrivial p
  let T := (relatives S R)^orbitLength t q j
  let F' := (T^8)^(lastHorizon t)
  have one : 1 ∈ T := one_mem_pow (Ready.has_one p)
  have sym : T⁻¹ = T := by unfold T;rw [← inv_pow,relatives_inv]
  have high : 5580015 ≤ 2*e := (by decide : 5580015 ≤ 2*2895500).trans (Nat.mul_le_mul_left 2 size.high)
  obtain ⟨P,pl⟩ := d.boundary_plane scale p high step
  have centr (Y) (y : Y ∈ F') : J*op Y = op Y*J := by
    unfold F' T at y
    rw [← pow_mul,← pow_mul] at y
    exact word_central p.left y
  exact terminal_orbit_count (D:=T) size pilot p.scale one sym seed light p.units
    centr pl d.rank sub apart net

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Separate the last orbit, using a supplementary argument in large dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem final_split_square (e : ℕ) (lo : 2634999 ≤ e) :
    2*(Rotations.Interval.splitAt e)+54 ≤ e+2577999 := by
  rw [splitAt_eq]
  omega

theorem final_flat (e : ℕ) (hi : 2895500 ≤ e) :
    2*min 159000 (max 1700 ((e-2577199)/2)) = 318000 := by
  omega

theorem final_split_cost (e : ℕ) (lo : 2895500 ≤ e) :
    2*(Rotations.Interval.splitAt e)+318000+2 ≤ 2*e ∧
      2*(Rotations.Interval.splitAt e)+2 ≤ e+2577900 := by
  rw [splitAt_eq]
  constructor <;> omega

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 5580005 ≤ 2685500+2577999+r)
    (room : z+t^r ≤ t^318649) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^2577999))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have room0 : z+t^r ≤ t^318650 := room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ww : r ≤ 318650 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room0)
  have el := reserveLevel p scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 2577999) (by omega) (by rw [scale.split_eq]; exact final_split_square e el) (by decide) ww z room0
  have r' := length_mono t q zj
  have l := jw.trans_le room0
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y : a.card ≤ 2^(finrank ℝ E*t^2577999)*b.card := by
    by_cases top : e < 2895500
    · exact u.fixed_orbit big scale top g.apart n
    have light := seed.2
    have hi' := scale.hi
    have len : powerLength t (finrank ℝ E) = 318000 := by
      rw [powerLength,scale.log_eq]; exact final_flat e (le_of_not_gt top)
    rw [len] at light
    have size : TerminalSize t (finrank ℝ E) e (splitSize t (finrank ℝ E)) := by
      have b := final_split_cost e (le_of_not_gt top)
      rw [scale.split_eq]
      exact ⟨big,le_of_not_gt top,hi',scale.lower,scale.upto,p.dim,b.1,b.2⟩
    have span : j+t^309240 ≤ t^318650 := by
      have a := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 309240 ≤ 318649)
      have m : 2*t^318649 ≤ t^318650 := by
        rw [pow_succ' t 318649]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact d.terminal_orbit scale p ⟨pilot_scale p.scale,rapid_scale p.scale⟩ size span
      (pow_subset_pow_right (Ready.has_one p) r' w) light g.subset g.apart n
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Two applications of the almost-invariant-vector argument at the longer scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}

theorem core_room (big : 6000001 ≤ t) :
    8/((2^(t^318300):ℕ):ℝ) ≤ ((tower t 318270)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 318270 < 318271) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*((2^(t^318260):ℕ):ℝ)*(tower t 318270)⁻¹)^2 ≤ 1 := by
  rw [tower_nat,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 318260 ≤ tower t 318261 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 318260).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 318270) (by decide : 2 ≠ 0))
  exact (mul_le_mul (cap big dim)
    ((pow_le_pow_left₀ (by have := tower_pos t 318260; positivity) a 2).trans
      (tower_raise big (by decide : 318261 < 318262) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < ((2^(t^318260):ℕ):ℝ)*((tower t 318240)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (cap big dim) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 318240 < 318241) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))


end Summand

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The light trace error survives compression at the selected exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.trace (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*(power t K₁*(2*(tower t 318200)⁻¹)+power t K₁*(2*(tower t 318200)⁻¹)) +
      (160:ℝ)*power t a ≤ power t (a+1) := by
  have b := s.big
  have km := s.ranges
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u : 4*(d:ℝ)*power t K₁*(tower t 318200)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul,mul_assoc]
    have x := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (power_pos b K₁).le) (by norm_num : (0:ℝ) ≤ 4)
    rw [power_mul] at x
    exact x.trans ((power_gain b (by omega : 3000001+K₁ < 4148002) (by norm_num)).trans
      (scaled_polynomial_le_tower b (by decide) _ (by decide)))
  linarith only [u,power_one b a,power_gain b (by omega : a < a+1)
    (by norm_num : (161:ℝ) ≤ 6000001)]

theorem Parameters.trim (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    power t K₁ * power t (a+1)^2 ≤ (d:ℝ)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (power_pos s.big e).le
    (show power t e ≤ d from Nat.cast_le.mpr s.low) 2)
  rw [power_pow,power_pow,power_mul]
  have h := s.span
  exact power_mono s.big (by omega)

theorem Parameters.cost (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    16*power t K₁^2*invPower t 11000000 ≤ 1 := by
  rw [power_pow,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos s.big _),one_mul]
  have := s.ranges
  exact power_gain s.big (by omega) (by norm_num)

theorem Parameters.range (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*invPower t 15000005 ≤ invPower t 11000000 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.hi) (invPower_pos s.big _).le).trans
    (power_inv_bound s.big (by decide))

theorem Parameters.fit (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)^2 * ((invPower t 15000005)⁻¹ * (9*(tower t 318200)⁻¹)) ≤
      (tower t 318190)⁻¹ := by
  have b := s.big
  rw [invPower,inv_inv,← mul_assoc,← mul_assoc,mul_comm _ (9:ℝ)]
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
    (power_pos b 15000005).le
  rw [power_pow,power_mul] at u
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 9))
    (inv_nonneg.mpr (tower_pos _ _).le)).trans
      (pay b (by decide) (by norm_num) (by decide) (by decide))

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Selected dimension covers the required fraction and the translated phase cost fits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.population (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*(160*t^a) + 8*t^(h₁+4-i)*t^(e-h₁) ≤ 3*d := by
  have z := s.start
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have h := s.span
  rw [← mul_assoc,mul_assoc 8,← pow_add]
  have u := (step s.big (by omega : a < e) (by decide : 4*160 ≤ 6000001)).trans s.low
  have v := (step s.big (by omega : (h₁+4-i)+(e-h₁) < e)
    (by decide : 8 ≤ 6000001)).trans s.low
  omega

theorem Parameters.test (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*((d:ℝ)*invPower t (i-3+3)) ≤ power t (h₁+4-i)*power t (e-h₁) := by
  rw [← mul_assoc,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos s.big _),power_mul,power_mul]
  have z := s.start
  have h := s.stop
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.high) (by norm_num : (0:ℝ) ≤ 4)).trans
    (power_gain s.big (by omega) (by norm_num))

theorem Parameters.labels (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (t^318270+3)*2 ≤ t^(e+J₁-i) ∧ 20*d+(t^318270+3)*2 ≤ t^3000004 := by
  have z := s.big
  have y := s.stop
  have h := step z (by decide : 318270 < 3000001) (by decide : 8 ≤ 6000001)
  have u : 0 < t^318270 := pow_pos (by omega : 0 < t) _
  have v := s.hi
  have w := step z (by decide : 3000001 < 3000004) (by decide : 21 ≤ 6000001)
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 3000001 ≤ e+J₁-i)
  omega

theorem Parameters.charge (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    t^(e+J₁-i)+(t^318270+3)*2 ≤ d*t^(z₁) := by
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have z := s.stop
  have w := s.labels.1
  refine (show _ ≤ 2*t^(e+J₁-i) by omega).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ s.low)
  rw [← pow_add]
  exact step s.big (by omega) (by decide)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Pay for simultaneous correction before taking words. The subsequent errors are still within the fine packing radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem pinch_price (big : 6000001 ≤ t) (lo : k ≤ 3000001) :
    power t k*(2*(tower t 318190)⁻¹) ≤ 1/2 ∧
    2*(tower t 318200)⁻¹+4*power t k*(tower t 318190)⁻¹ ≤ (tower t 318180)⁻¹ := by
  have h := pay big (by omega : k ≤ 25000000) (by norm_num : (8:ℝ) ≤ 80000)
    (by decide : 4 < 318190) (by decide : 318180 < 318190)
  have v := tower_fraction big (by decide : 3 < 318200) (by decide : 318180 < 318200)
    (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000))
  constructor
  · linarith only [h,unit big (by decide : 2 ≤ 318180)]
  linarith only [h,v]

theorem gap_eq (t : ℕ) : invPower (t^3000001) 5 = invPower t 15000005 := by
  unfold invPower power
  rw [← pow_mul]

theorem gap_slack (big : 6000001 ≤ t) :
    wordEps (t^317900) ≤ invPower (t^3000001) 5 := by
  rw [gap_eq,invPower,← one_div]
  change (tower t 317900)⁻¹ ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (power_pos big 15000005) (scaled_polynomial_le_tower big
    (by decide : 15000005 ≤ 25000000) 317900 (by decide))

theorem Parameters.budget (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    SummandBudget t e i K₁ h₁ J₁ p₁ d (t^a) (t^318270) (t^(h₁+4-i)) (tower t 318200)⁻¹
      (tower t 318160)⁻¹ (tower t 318180)⁻¹ (tower t 318190)⁻¹
        (power t (a+1)) (invPower t 15000005) (invPower t 11000000) := by
  have b := s.big
  have bounds := s.ranges
  obtain ⟨pinch,price⟩ := pinch_price b (by omega : h₁+4-i ≤ 3000001)
  refine ⟨(unit b (by decide : 2 ≤ 318200)).trans_lt (by norm_num),s.trace,s.trim,s.cost,
    s.mass,invPower_pos b _,s.range,s.population,s.fit,pinch,price,(inv_pos.mpr (tower_pos _ _)).le,
    wordEps_mono (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 318160 ≤ 318180)),?_,
    wordEps_mono (step b (by decide) (by decide)),s.labels.1,
    le_rfl,?_,?_,?_,gap_slack b,s.test,s.labels.2,?_,?_,s.hi⟩
  · rw [tower_nat]
    exact tower_fraction b (by decide) (by decide) le_rfl
  · have := s.span
    exact (step b (by omega : a < e) (by decide)).trans s.low
  · exact (unit b (by decide)).trans (by norm_num)
  · linarith only [unit b (by decide : 2 ≤ 318160)]
  · have := s.stop
    omega
  · have := s.lo
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans s.low

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Use the second cutoff at an inverse polynomial scale. All errors fit in the original arc and plane estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.cut (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*invPower t 3000005 ≤ 1/4 ∧
    cutError d (invPower t 3000005) (tower t 318240)⁻¹ ≤ (tower t 318200)⁻¹ ∧
    (tower t 318240)⁻¹*(invPower t 3000005)⁻¹*(invPower t 3000005)⁻¹ ≤
      (tower t 318200)⁻¹ := by
  have b := s.big
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  refine ⟨?_,?_,?_⟩
  · have x := (mul_le_mul_of_nonneg_right h (invPower_pos b _).le).trans
      (power_inv_bound b (by decide : 3000001+1 ≤ 3000005))
    exact x.trans ((invPower_tiny b (by decide)).trans (by norm_num))
  · rw [cutError,invPower,inv_inv,← mul_assoc,← mul_assoc,mul_comm _ (2:ℝ)]
    have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
      (power_pos b 3000005).le
    rw [power_pow,power_mul] at u
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
      (inv_nonneg.mpr (tower_pos _ _).le)).trans
        (pay b (by decide) (by norm_num) (by decide) (by decide))
  rw [invPower,inv_inv,mul_assoc,power_mul,mul_comm]
  exact tower_fraction b (by decide : 3 < 318240) (by decide)
    (scaled_polynomial_le_tower b (by decide) _ (by decide))

theorem Parameters.fraction (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*t^a < d ∧ 2560*power t a ≤ d := by
  have h := s.span
  have u := (step s.big (by omega : a < e) (by decide : 2560 ≤ 6000001)).trans s.low
  have z := s.big
  exact ⟨(Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega : 0 < t) _)).trans_le u,
    by unfold power; exact_mod_cast u⟩

theorem Parameters.large (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) (le : x ≤ 1/2) (nn : 0 ≤ x) :
    1280*power t a + 2*(d:ℝ)*x^2 ≤ d := by
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn le 2) (Nat.cast_nonneg (α := ℝ) d)
  linarith only [z,s.fraction.2]

theorem Parameters.basic (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    8*(((t^a+t^a:ℕ)):ℝ)+2*(d:ℝ)*(3*(tower t 318270)⁻¹)^2 ≤ (d:ℝ)*1^2 ∧
    8*((160*t^a:ℕ):ℝ)+2*(d:ℝ)*((tower t 318160)⁻¹+(tower t 318160)⁻¹+
      (invPower (t^3000001) 5+invPower (t^3000001) 5))^2 ≤ (d:ℝ) := by
  have b := s.big
  have u := (tower_pos t 318270).le
  have v := (tower_pos t 318160).le
  have z := invPower_pos b 15000005
  constructor
  · rw [Nat.cast_add,one_pow,mul_one]
    have y := s.large (by linarith only [unit b (by decide : 2 ≤ 318270)] :
      3*(tower t 318270)⁻¹ ≤ 1/2) (by positivity)
    unfold power at y
    linarith only [y,Nat.cast_nonneg (α := ℝ) (t^a)]
  rw [gap_eq,Nat.cast_mul,Nat.cast_ofNat]
  have h := invPower_tiny b (by decide : 1 ≤ 15000005)
  rw [← mul_assoc,show (8:ℝ)*160 = 1280 by norm_num]
  exact s.large (by linarith only [h,unit b (by decide : 2 ≤ 318160)]) (by positivity)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
