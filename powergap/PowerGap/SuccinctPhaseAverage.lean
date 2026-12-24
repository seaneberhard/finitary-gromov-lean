/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PowerGap.PilotPrelude
public import PowerGap.PulseArithmetic
public import PowerGap.PulseDigits
public import PowerGap.SuccinctJetRoom
public import PowerGap.SuccinctJointCluster
public import PowerGap.SuccinctNearScalar
public import PowerGap.SuccinctPulseCommutator
public import PowerGap.SuccinctSpectralMinor
public import PowerGap.SuccinctSphericalCode

/-! Fourth moment obstruction to uniformly small paired entries of the commutator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {h q : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t : ℕ}

theorem offLine_norm (J K M : E →L[ℝ] E) (n : ‖x‖ = 1) :
    ‖offLine J K M x‖ ≤ ‖M‖ :=
  ((fieldLine J K x)ᗮ.norm_starProjection_apply_le _).trans
    ((M.le_opNorm _).trans_eq (by rw [n,mul_one]))

theorem offLine_bounds (J K : E →L[ℝ] E) (n : ‖x‖ = 1) (a : ‖offset Y‖ ≤ h) :
    ‖offLine J K (offset Y) x‖ ≤ h ∧
    ‖offLine J K (offset Y) x + offLine J K (adjoint (offset Y)) x‖ ≤ h^2 := by
  refine ⟨(offLine_norm _ _ _ n).trans a,?_⟩
  unfold offLine
  rw [← map_add,← add_apply]
  exact (offLine_norm _ _ _ n).trans ((offset_adj_error Y).trans
    (pow_le_pow_left₀ (norm_nonneg _) a 2))

theorem offLine_fourth (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (a : ‖offset Y‖ ≤ h) (b : h ≤ 1) (g : h^3 ≤ q)
    (l : MomentLaw μ t Q J K) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E)
    (e : 8*(dR E)^6*(tower t 480810)⁻¹ ≤ h^6)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q) :
    ‖offLine J K (offset Y) x‖^4 ≤ (finrank ℝ E : ℝ)*
        (52*((finrank ℝ E:ℝ)^2+1)^4 + 2)*q^2 := by
  have hp := (norm_nonneg _).trans a
  have v := pow_le_pow_left₀ (show 0 ≤ h^3 by positivity) g 2
  rw [← pow_mul] at v
  change h^6 ≤ q^2 at v
  have w := pow_le_pow_left₀ (show 0 ≤ q+4*h^3 by
    have qp := (show 0 ≤ h^3 by positivity).trans g
    positivity) (show q+4*h^3 ≤ 5*q by linarith only [g]) 2
  let a₀ := offLine J K (offset Y) x
  let c₀ := offLine J K (adjoint (offset Y)) x
  let F (R S : Rot E) := ⟪R.symm a₀,S.symm c₀⟫^2
  have p : twoDraw μ F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(26*q^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr u hu
    obtain ⟨x₀,z₀,U,V,i,j,k,y⟩ := mixed_witness s f n (offset Y) r.2 u.2 d
    refine ⟨_,_,_,_,y,(shift_bracket l j k o (a.trans b) i.left.le i.right.le).trans ?_⟩
    have z := pulse_estimate a m i
    linarith only [z,w,e,v]
  obtain ⟨i,j⟩ := offLine_bounds J K n a
  refine (gram_cross μ i j).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 2*twoDraw μ F + 2*h^6 ≤ _
  linarith only [p,v]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An off-line column yields another word with a large entry on two orthogonal field lines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
variable {h B : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t : ℕ}

def StrongEntry (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (B : ℝ) (Y : Rot E) :=
  ∃ p w : E, LinePair J K Q p w ∧ B^5 * ‖offset Y‖^5 ≤ |⟪offset Y p,w⟫|^4

def StrongColumn (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (B : ℝ) (Y : Rot E) :=
  ∃ x : E, fieldLine J K x ≤ Qᗮ ∧ ‖x‖ = 1 ∧ B^5 * ‖offset Y‖^5 ≤ ‖offLine J K (offset Y) x‖^4

theorem StrongEntry.column (v : StrongEntry J K Q B Y) : StrongColumn J K Q B Y := by
  obtain ⟨x,z,e,l⟩ := v
  refine ⟨x,e.first,e.left,l.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 4)⟩
  have p : z ∈ (fieldLine J K x)ᗮ := perp_symmetry e.apart (fieldLine_self _ _ _)
  have i := inner_estimate (offLine J K (offset Y) x) e.right.le
  rwa [offLine,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr p] at i

structure PulseData (μ : Law E) (t : ℕ) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (B : ℝ) : Prop where
  scalar : ScalarList J K
  moment : MomentLaw μ t Q J K
  order : 4 ≤ momentOrder t (finrank ℝ E)
  dim : 12*(finrank ℝ Q + 20) < finrank ℝ E
  base : 32 ≤ B
  large : (finrank ℝ E : ℝ)*(52*((finrank ℝ E:ℝ)^2+1)^4+2) < B^2

theorem PulseData.propagate (p : PulseData μ t Q J K B)
    (a : 0 < ‖offset Y‖) (b : ‖offset Y‖ ≤ 1)
    (e : 8*(dR E)^6*(tower t 480810)⁻¹ ≤ ‖offset Y‖^6)
    (v : StrongColumn J K Q B Y) :
    ∃ r ∈ μ.atoms, ∃ s ∈ μ.atoms, ‖offset Y‖^3 ≤ ‖offset (pulse Y r.2 s.2)‖ ∧
      ‖offset (pulse Y r.2 s.2)‖ ≤ 2*‖offset Y‖^2 ∧ StrongEntry J K Q B (pulse Y r.2 s.2) := by
  obtain ⟨x,f,n,w⟩ := v
  let q := ‖offLine J K (offset Y) x‖^2 / B
  obtain ⟨g,j,i⟩ := pulse_scale p.base a b w (show q = _ from rfl)
  have z : ∃ r ∈ μ.atoms, ∃ s ∈ μ.atoms,
      ¬OnPairs J K Q (offset (pulse Y r.2 s.2)) q := by
    by_contra! m
    have l := offLine_fourth p.scalar f n le_rfl b g p.moment p.order p.dim e m
    exact pulse_contradiction a p.base w i l p.large
  obtain ⟨r,hr,s,hs,y⟩ := z
  unfold OnPairs at y
  push Not at y
  obtain ⟨u,z,m,l⟩ := y
  have k := (pulse_bounds (Y := Y) le_rfl r.2 s.2).1
  have t₁ := (inner_estimate (offset (pulse Y r.2 s.2) u) m.right.le).trans
    ((offset (pulse Y r.2 s.2)).le_opNorm _)
  rw [m.left,mul_one] at t₁
  have t₂ : 0 < B := by linarith only [p.base]
  refine ⟨r,hr,s,hs,g.trans (l.le.trans t₁),k,u,z,m,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 5)
    (by positivity)).trans (j.trans (pow_le_pow_left₀ ((by positivity : 0 ≤ ‖offset Y‖^3).trans g) l.le 4))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Iterate the commutator while charging a factor of sixteen in length at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable [DecidableEq (Rot E)] {D : Finset (Rot E)}
  {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t j m : ℕ} {B ζ H : ℝ}

omit [FiniteDimensional ℝ E] in
theorem pulse_word (one : 1 ∈ D) (sym : D⁻¹ = D) (y : Y ∈ D^m) (u : U ∈ D^m) (v : V ∈ D^m) :
    pulse Y U V ∈ D^(16*m) := by
  have f {R : Rot E} (r : R ∈ D^m) : R⁻¹*Y*R ∈ D^(m+m+m) := by
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (word_inv sym r) y) r
  have l := mul_mem_mul (mul_mem_mul (mul_mem_mul (f u) (f v)) (word_inv sym (f u)))
    (word_inv sym (f v))
  rw [← pow_add,← pow_add,← pow_add] at l
  exact pow_subset_pow_right one (by omega) l

theorem PulseData.iterate (p : PulseData μ t Q J K B)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (a : 0 < ζ) (z : ζ ≤ H)
    (e : 8*(dR E)^6*(tower t 480810)⁻¹ ≤ ζ^6)
    (j : ℕ) (step : ‖offset Y‖ ≤ 2^j*H)
    (small : ‖offset Y‖ ≤ 1/4) (low : ζ ≤ ‖offset Y‖)
    (w : ∀ r ∈ μ.atoms, r.2 ∈ D^m) (y : Y ∈ D^m) (c : StrongColumn J K Q B Y) :
    ∃ V ∈ D^(16^(j+1)*m), ζ^3 ≤ ‖offset V‖ ∧ ‖offset V‖ ≤ H ∧ StrongEntry J K Q B V := by
  induction j generalizing Y m with
  | zero =>
    obtain ⟨r,hr,s,hs,k,l,u⟩ := p.propagate (a.trans_le low) (by linarith only [small])
      (e.trans (pow_le_pow_left₀ a.le low 6)) c
    rw [pow_zero,one_mul] at step
    rw [pow_one]
    refine ⟨_,pulse_word one sym y (w r hr) (w s hs),(pow_le_pow_left₀ a.le low 3).trans k,
      l.trans ?_,u⟩
    nlinarith only [step,mul_le_mul_of_nonneg_right small (norm_nonneg (offset Y)),norm_nonneg (offset Y)]
  | succ j ih =>
    obtain ⟨r,hr,s,hs,k,l,u⟩ := p.propagate (a.trans_le low) (by linarith only [small])
      (e.trans (pow_le_pow_left₀ a.le low 6)) c
    have v := pulse_word one sym y (w r hr) (w s hs)
    by_cases h : ‖offset (pulse Y r.2 s.2)‖ ≤ H
    · have r₀ : 16*m ≤ 16^(j+1+1)*m :=
        Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) (by omega))
      exact ⟨_,pow_subset_pow_right one r₀ v,(pow_le_pow_left₀ a.le low 3).trans k,h,u⟩
    have dec : ‖offset (pulse Y r.2 s.2)‖ ≤ ‖offset Y‖/2 := by
      nlinarith only [l,mul_le_mul_of_nonneg_right small (norm_nonneg (offset Y))]
    rw [pow_succ,mul_assoc]
    refine ih (Y := pulse Y r.2 s.2) ?_ ?_ (z.trans (le_of_not_ge h)) ?_ v u.column
    · rw [pow_succ] at step
      linarith only [step,dec]
    · linarith only [small,dec]
    · exact fun r hr => pow_subset_pow_right one (by omega) (w r hr)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A packing cap for longer words controls every good column of a short small displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {Q : Submodule ℝ E} {μ : Law E} {Y : Rot E} {t j n m k L : ℕ} {B ζ H δ r : ℝ}
  [DecidableEq (Rot E)] {D : Finset (Rot E)}

structure PulseCut (t d w j k m n : ℕ) (B ζ H δ : ℝ) : Prop where
  pos : 0 < ζ
  range : ζ ≤ H
  unit : H ≤ 1
  steps : 1 ≤ 2^j * H
  delta : 0 ≤ δ
  finest : 2*δ ≤ ζ^6
  loss : 8*(d:ℝ)^6*(tower t 480810)⁻¹ ≤ ζ^6
  error : (d:ℝ)^8*(tower t 480810)⁻¹ ≤ ζ^3
  fourth : 16*(d:ℝ)^2 < B^5
  digits : (4*((k*m:ℕ):ℝ)^2)^2 * H ≤ 1
  dim : 4*w + 8 + 8*n ≤ d
  rank : 2*k ≤ n^2

variable [Nontrivial E]

theorem no_strong_entry (p : PulseData μ t Q J K B)
    (g : PulseCut t (finrank ℝ E) (finrank ℝ Q) j k m n B ζ H δ)
    (one : 1 ∈ D) (cap : SmallPacking D k m δ)
    (word : ∀ z ∈ μ.atoms, z.2⁻¹ * Y * (z.2⁻¹)⁻¹ ∈ D)
    (l : ζ^3 ≤ ‖offset Y‖) (h : ‖offset Y‖ ≤ H) :
    ¬StrongEntry J K Q B Y := by
  rintro ⟨x,z,a,v⟩
  have zp := g.pos
  have u := (show 0 < ζ^3 by positivity).trans_le l
  have i : dR E^8 * (tower t 480810)⁻¹ ≤ (√‖offset Y‖)^2 := by
    rw [Real.sq_sqrt u.le]
    exact g.error.trans l
  have b := local_rigidity p.moment p.order p.scalar g.dim g.rank i (sqrt_nonneg _) le_rfl
    one cap g.delta word u
    (pulse_digit_room zp l h g.unit g.finest g.digits)
  exact (pulse_digit_max u (h.trans g.unit) (dR_nonneg E) g.fourth).not_ge
    (v.trans (pow_le_pow_left₀ (abs_nonneg _) (b _ _ a) 4))

def GoodColumns (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (A : E →L[ℝ] E) (r : ℝ) :=
  ∀ x : E, fieldLine J K x ≤ Qᗮ → ‖x‖ = 1 → ‖offLine J K A x‖ ≤ r

theorem PulseData.control (p : PulseData μ t Q J K B)
    (g : PulseCut t (finrank ℝ E) (finrank ℝ Q) j k m n B ζ H δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (cap : SmallPacking (D^(3*(16^(j+1)*L))) k m δ)
    (w : ∀ r ∈ μ.atoms, r.2 ∈ D^L) (y : Y ∈ D^L)
    (l : ζ ≤ ‖offset Y‖) (h : ‖offset Y‖ ≤ 1/4)
    (b : B^5 * ‖offset Y‖ ≤ r^4) (rp : 0 ≤ r) :
    GoodColumns J K Q (offset Y) (r*‖offset Y‖) := by
  intro x f u
  by_contra! j₀
  have v : StrongColumn J K Q B Y := by
    refine ⟨x,f,u,le_trans ?_ (pow_le_pow_left₀ (by positivity) j₀.le 4)⟩
    rw [mul_pow,pow_succ ‖offset Y‖ 4,← mul_assoc]
    convert mul_le_mul_of_nonneg_right b (show 0 ≤ ‖offset Y‖^4 by positivity) using 1
    ring
  obtain ⟨V,i,a,c,z⟩ := p.iterate one sym g.pos g.range g.loss j
    ((show ‖offset Y‖ ≤ 1 by linarith only [h]).trans g.steps) h l w y v
  refine no_strong_entry p g (one_mem_pow one) cap ?_ a c z
  intro s hs
  have q : L ≤ 16^(j+1)*L := Nat.le_mul_of_pos_left L (by positivity)
  have o := pow_subset_pow_right one q (w s hs)
  have t₁ := mul_mem_mul (mul_mem_mul (word_inv sym o) i) (word_inv sym (word_inv sym o))
  rw [← pow_add,← pow_add] at t₁
  exact pow_subset_pow_right one (by omega) t₁

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Choice of starting and stopping radii for the commutator iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem pulse_cut (big : 6000001 ≤ t) (start : 2323999 ≤ e) (scale : BlockScale t d e) (rk : w ≤ t^(splitSize t d))
    (dim : d ≤ t^3000001) :
    PulseCut t d w (t^479885) (digitRank t e) (digitBase t e) (t^(e-2))
      (tower t 12) (tower t 480660)⁻¹ (tower t 479885)⁻¹ (tower t 480910)⁻¹ := by
  obtain ⟨x,y,u⟩ := pulse_parameters big dim
  obtain ⟨a,b⟩ := digit_dimensions big scale rk
  exact ⟨inv_pos.mpr (tower_pos _ _),
    inv_anti₀ (tower_pos _ _) (tower_mono big (by decide)),
    inv_le_one_of_one_le₀ (tower_one _ _),(mul_inv_cancel₀ (tower_pos t 479885).ne').symm.le,
    inv_nonneg.mpr (tower_pos _ _).le,x,y,u,pulse_fourth big dim,
    pulse_digits big start scale.hi,a,b⟩

theorem pulse_room (big : 6000001 ≤ t) (scale : BlockScale t d e) (rk : w ≤ t^(splitSize t d)) :
    12*(w+20) < d := by
  have h := scale.lo
  have b := scale.remaining
  have p : 1 ≤ t^(splitSize t d) := one_le_pow₀ (by omega)
  refine lt_of_lt_of_le ?_ scale.lower
  refine (show 12*(w+20) < 300*t^(splitSize t d) by omega).trans_le ?_
  exact (Nat.mul_le_mul_right _ (by omega : 300 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Include all successive commutator letters in the digit cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


variable {h : ℕ}

def pulseLength (t e q j : ℕ) :=
  3*(16^(t^479885+1)*(2*orbitLength t q j)) * (digitRank t e*digitBase t e)

theorem pulse_factor (big : 6000001 ≤ t) : 16^(t^479885+1) ≤ 2^(t^479886) := by
  rw [show (16:ℕ)=2^4 by decide,← pow_mul]
  have v := pow_pos (by omega : 0 < t) 479885
  rw [pow_succ' t 479885]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 4*(t^479885+1) ≤ 8*t^479885) (Nat.mul_le_mul_right _ (by omega))

theorem pulse_upper (big : 6000001 ≤ t) (a₀ : 2323999 ≤ e) (b₀ : e ≤ 3000001) (q : ℕ)
    (step : j ≤ t^480650) :
    pulseLength t e q j ≤ 2^(t^480910)*(q+1) := by
  have a : 6*(digitRank t e*digitBase t e) ≤ 2^(t^479886) := by
    have v := tower_times big (tower_up big 3 (by decide) (by norm_num : (6:ℝ) ≤ 80000))
      (digit_count big b₀) (by decide : 3 < 479886) (by omega) (Nat.cast_nonneg _)
    unfold tower at v
    exact_mod_cast v
  have f : 16^(t^479885+1)*(6*(digitRank t e*digitBase t e)) ≤ 2^(t^479887) := by
    apply (Nat.mul_le_mul (pulse_factor big) a).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by decide) (by decide))
  refine le_trans ?_ ((Nat.mul_le_mul f (orbit_upper big q step)).trans ?_)
  · unfold pulseLength
    exact le_of_eq (by ring)
  rw [← Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide)))

theorem pulse_limit (big : 6000001 ≤ t) (a₀ : 2323999 ≤ e) (b₀ : e ≤ 3000001) (len : q ≤ 2^(t^2122963)) (step : j ≤ t^480650) :
    2*pulseLength t e q j ≤ 2^(t^2122975) := by
  have p : 1 ≤ (2:ℕ)^(t^2122963) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^2122963) := by omega
  refine (Nat.mul_le_mul_left 2 (pulse_upper big a₀ b₀ q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 480910 < 2122964)
    (by decide : 2122963 < 2122964)
  have f : t^2122964 + 2 ≤ t^2122975 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 2122964 < 2122975) (by decide : 1 < 2122975)
  omega

theorem pulse_width (big : 6000001 ≤ t) (a₀ : 2323999 ≤ e) (b₀ : e ≤ 3000001) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 480925)⁻¹) (step : j ≤ t^480650) :
    adjustedWidth t i h (pulseLength t e q j) ≤ (tower t 480910)⁻¹ := by
  have r : tower t 480925 ≤ ((↑(2^(t^2122975):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 480925 ≤ 2122975)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  have k : (↑(pulseLength t e q j):ℝ) ≤ tower t 480910*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast pulse_upper big a₀ b₀ q step
  have g : pulseLength t e q j * blockTrack t i h ≤ tower t 480910 * (2*(tower t 480925)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right k (track_positive big _ _).le).trans ?_
    rw [mul_assoc,add_mul,one_mul,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact small_margin (tower_big big _ (by decide)) (tower_raise big (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Fixed coarse and fine resolutions through all net comparisons. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


def fixedR (t : ℕ) := resolution t (t^32)
def fixedS (t : ℕ) := intermediate t (t^32)
def fixedFine (t : ℕ) := resolution t (t^32+1)

theorem fixed_floor (big : 6000001 ≤ t) (j : ℕ) (a : j ≤ t^32+1) :
    (tower t 39)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^32 := one_le_pow₀ (by omega)
  have k : 2*j+1 ≤ t^33 := by
    rw [pow_succ' t 32]
    exact le_trans (by omega : 2*j+1 ≤ 5*t^32) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem fixed_upper (t : ℕ) : fixedR t ≤ (tower t 36)⁻¹ := by
  rw [fixedR,resolution,dyadic]
  apply inv_anti₀ (tower_pos _ _)
  unfold tower
  rw [← pow_mul,show 36 = 4+32 by decide,pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

theorem fixed_width (big : 6000001 ≤ t) :
    (tower t 480660)⁻¹ ≤ fixedFine t :=
  (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 39 ≤ 480660))).trans
    (fixed_floor big _ le_rfl)

theorem fixed_columns (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 3000001) :
    √x*(2*fixedR t) ≤ (tower t 25)⁻¹ ∧
      4*x*(tower t 4)⁻¹ ≤ 1 ∧ √x*fixedR t ≤ (tower t 4)⁻¹ := by
  obtain ⟨a,b⟩ := dimension_small big p dim
  have v : √x*(2*fixedR t) ≤ (tower t 25)⁻¹ := by
    rw [mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fixed_upper t) (by positivity)).trans
      (tower_fraction big (by decide) (by decide) b)
  refine ⟨v,?_,?_⟩
  · rwa [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  refine le_trans ?_ (v.trans (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide))))
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (dyadic_pos _ _).le
    (by norm_num : (1:ℝ) ≤ 2)) (sqrt_nonneg _)

theorem fixed_pairs (big : 6000001 ≤ t) (b : y ≤ (tower t 25)⁻¹) :
    y ≤ 1/4 ∧ (tower t 12)^5*y ≤ ((tower t 4)⁻¹)^4 := by
  refine ⟨b.trans ?_,(mul_le_mul_of_nonneg_left b (pow_nonneg (tower_pos _ _).le _)).trans ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (tower_up big _ (by decide) (by norm_num))
  exact tower_margin big (tower_raise big (by decide : 12 < 13) (by omega)) (by decide)
    (by decide) (by omega)

theorem fixed_record (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 3000001) :
    1+(tower t 51)⁻¹ ≤ 2^(t^52)*(tower t 51)⁻¹ ∧
      4*x*(tower t 51)⁻¹ ≤ fixedFine t := by
  constructor
  · have a : (tower t 51)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
    apply le_trans (by linarith only [a] : 1+(tower t 51)⁻¹ ≤ 2)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact tower_times big (tower_up big 3 (by decide) (by norm_num))
      (le_refl (tower t 51)) (by decide : 3 < 52) (by decide) (tower_pos _ _).le
  exact (tower_fraction big (b := 39) (by decide) (by decide) (dimension_small big p dim).1).trans
    (fixed_floor big _ le_rfl)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! No pair can violate the column estimate, even after allowing every commutator step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

theorem reserveLevel (p : Ready big i h S R J K) (scale : BlockScale t (finrank ℝ E) e) :
    2323999 ≤ e := by
  rw [← scale.log_eq]
  exact Nat.le_log_of_pow_le (by omega) p.reserve

theorem Design.pulse_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^480650) :
    SmallPacking ((relatives S R)^(3*(16^(t^479885+1)*(2*orbitLength t q j))))
      (digitRank t e) (digitBase t e) (tower t 480910)⁻¹ := by
  intro F u f
  rw [← pow_mul] at u
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big (reserveLevel p scale) scale.hi d.length step) F u ?_)
    (digit_overflow big scale.lo scale.hi)
  intro V v W w ne
  exact (pulse_width big (reserveLevel p scale) scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)

theorem Design.pulse_data (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    PulseData law t Q J K (tower t 12) := by
  have g : 4 ≤ momentOrder t (finrank ℝ E) :=
    (show 4 ≤ t by omega).trans ((le_self_pow₀ (by omega) (by decide : 65 ≠ 0)).trans
      (moment_order_base big _))
  exact ⟨p.units,d.moments,g,pulse_room big scale d.rank,
    tower_up big _ (by decide) (by norm_num),pulse_large big p.dim⟩

theorem Design.pulse_pairs (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^480650)
    (u : U ∈ (relatives S R)^orbitLength t q j)
    (v : V ∈ (relatives S R)^orbitLength t q j)
    (low : fixedFine t < separation U V) (near : separation U V ≤ 2*fixedR t) :
    GoodColumns J K Q (offset (U⁻¹*V)) ((tower t 4)⁻¹ * ‖offset (U⁻¹*V)‖) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 3000001 := Nat.cast_le.mpr p.dim
  have rr := fixed_columns big (dR_nonneg E) ed
  have x : ‖offset (U⁻¹*V)‖ = ‖op U-op V‖ := by rw [relative_norm,norm_sub_rev]
  have w := (fixed_width big).trans (low.le.trans (separation_le _ _))
  have g := (op_le_separation U V).trans
    ((mul_le_mul_of_nonneg_left near (sqrt_nonneg _)).trans rr.1)
  rw [← x] at w g
  obtain ⟨sm,fit⟩ := fixed_pairs big g
  refine (d.pulse_data scale p).control (pulse_cut big (reserveLevel p scale) scale d.rank p.dim) (Ready.has_one p)
    (relatives_inv S R) (d.pulse_cap scale p step) ?_ ?_ w sm fit
    (inv_nonneg.mpr (tower_pos _ _).le)
  · intro z hz
    have m := orbit_poly big q j 0 (by decide)
    rw [pow_zero,one_mul] at m
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hz)
  rw [two_mul,pow_add]
  exact mul_mem_mul (word_inv (relatives_inv _ _) u) v

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Cesàro averaging of twisted powers gives a sharp inverse-length error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Quantitative phase estimates on a single branch of the exponential. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Lifting a nearly multiplicative phase on a finite interval to a nearly additive real path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Summing a single difference in both orders gives a uniform character approximation with no factor of the interval length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end
