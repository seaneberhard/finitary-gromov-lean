/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BracketLaw
public import PowerGap.IntervalPilotBiasedWord
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.IntervalPilotLocalRigidity
public import PowerGap.IntervalPilotMixedDiagonal
public import PowerGap.IntervalPilotMixedEntry
public import PowerGap.PilotPrelude
public import PowerGap.PulseArithmetic
public import PowerGap.PulseDigits
public import PowerGap.PulseMatrix

/-! One of the four ordinary entries controls the mixed correlation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable {Q : Submodule ℝ E} {p w : E}

theorem bracket_rectangle (A B C D : E →L[ℝ] E) (p w : E) (R S : Rot E) :
    bracketEntry (A-B) (C-D) p w R S = bracketEntry A C p w R S -
      bracketEntry B C p w R S - (bracketEntry A D p w R S - bracketEntry B D p w R S) := by
  simp only [bracketEntry,lieDelta,back_sub,mul_sub,sub_mul,sub_apply,inner_sub_left]
  ring

theorem four_entries {a b c d y : ℝ} (h : a-b-(c-d) = -4*y) :
    y^2 ≤ a^2 ∨ y^2 ≤ b^2 ∨ y^2 ≤ c^2 ∨ y^2 ≤ d^2 := by
  by_contra! w
  obtain ⟨e,f,g,k⟩ := w
  have u := congrArg (· * y) h
  nlinarith only [e,f,g,k,u,sq_nonneg (a+y),sq_nonneg (b-y),sq_nonneg (c-y),sq_nonneg (d+y)]

theorem mixed_witness (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫^2 ≤
        (bracketEntry (back g M) (back k M) p w R S)^2 := by
  obtain ⟨p,w,g,k,e,u,v,i⟩ := bracket_mixed s f n M R S d
  rw [reflectGap,back_sub,back_sub,← back_chain,← back_chain,bracket_rectangle] at i
  have a := field_sign s f
  rcases four_entries i with j|j|j|j
  · exact ⟨p,w,g,k,e,u,v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,v,j⟩
  · exact ⟨p,w,_,_,e,u,a.product v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,a.product v,j⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Dimension cost for an adaptive commutator entry. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem finite_from_list {I : Type} {D : Submodule ℝ (I → ℝ)} {m : ℕ} (h : HasList D m) :
    FiniteDimensional ℝ D := by
  obtain ⟨A,_,u,rfl,_⟩ := h
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range u)

theorem bracket_budget (μ : Law E) (g : Rot E → Rot E → ℝ) {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ∃ A B : E →L[ℝ] E, ∃ x z : E,
      g r.2 s.2 ≤ (bracketEntry A B x z r.2 s.2)^2 ∧
      twoDraw μ (fun R S => (bracketEntry A B x z R S)^2) ≤ c) :
    twoDraw μ g ≤ ((finrank ℝ E:ℝ)^2+1)^4*c := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨W,a,_,w⟩ := coordinate_space (fun p : Rot E × Rot E => p.1) e
  obtain ⟨T,b,_,v⟩ := coordinate_space (fun p : Rot E × Rot E => p.2) e
  have l := (a.mul a).mul (b.mul b)
  have := finite_from_list l
  refine (restricted_bracket_bound μ W T w v g pos h).trans
    (mul_le_mul_of_nonneg_right ?_ pos)
  have d := l.bound
  rw [Fintype.card_fin] at d
  exact_mod_cast d.trans_eq (show (_ : ℕ) = (finrank ℝ E ^ 2 + 1)^4 by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pass from a group commutator to a quadratic matrix expression with a cubic error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable {h q : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y R S : Rot E}

def pulse (Y R S : Rot E) :=
  (R⁻¹*Y*R) * (S⁻¹*Y*S) * (R⁻¹*Y*R)⁻¹ * (S⁻¹*Y*S)⁻¹

theorem pulse_bounds (a : ‖offset Y‖ ≤ h) (R S : Rot E) :
    ‖offset (pulse Y R S)‖ ≤ 2*h^2 ∧
    ‖offset (pulse Y R S) - lieDelta (back R (offset Y)) (back S (offset Y))‖ ≤ 4*h^3 := by
  have w (U : Rot E) : ‖op (U⁻¹*Y*U)-1‖ ≤ h := by
    rw [shift_back]
    exact (back_bound _ _).trans a
  have c := pulse_remainder (w R) (w S)
  rw [shift_back,shift_back] at c
  exact c

theorem pulse_estimate (a : ‖offset Y‖ ≤ h)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q)
    (p : LinePair J K Q x z) :
    twoDraw μ (fun R S => bracketEntry (offset Y) (offset Y) x z R S ^ 2) ≤
      (q+4*h^3)^2 := by
  refine (two_draw_le μ (g := fun _ _ => (q+4*h^3)^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := (pulse_bounds a r.2 s.2).2
    rw [norm_sub_rev] at b
    exact (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) ((m r hr s hs).perturb b _ _ p) 2)
  · simp only [twoDraw,Law.mean_const]

theorem offset_adj_error (Y : Rot E) :
    ‖offset Y + adjoint (offset Y)‖ ≤ ‖offset Y‖^2 := by
  have u : adjoint (op Y)*op Y = 1 := by
    rw [reverse_adj,← map_mul,inv_mul_cancel,map_one]
  have i : offset Y + adjoint (offset Y) = -(adjoint (offset Y) * offset Y) := by
    rw [offset,map_sub,adjoint_one,sub_mul,mul_sub,u,mul_one,one_mul]
    abel
  rw [i,norm_neg,sq]
  exact (norm_mul_le _ _).trans_eq (by rw [adjoint.norm_map])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Fourth moment obstruction to uniformly small paired entries of the commutator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
    (e : 8*(dR E)^6*(tower t 20610)⁻¹ ≤ h^6)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An off-line column yields another word with a large entry on two orthogonal field lines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
    (e : 8*(dR E)^6*(tower t 20610)⁻¹ ≤ ‖offset Y‖^6)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Iterate the commutator while charging a factor of sixteen in length at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
    (e : 8*(dR E)^6*(tower t 20610)⁻¹ ≤ ζ^6)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A packing cap for longer words controls every good column of a short small displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
  loss : 8*(d:ℝ)^6*(tower t 20610)⁻¹ ≤ ζ^6
  error : (d:ℝ)^8*(tower t 20610)⁻¹ ≤ ζ^3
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
  have i : dR E^8 * (tower t 20610)⁻¹ ≤ (√‖offset Y‖)^2 := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choice of starting and stopping radii for the commutator iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem pulse_cut (big : 6000001 ≤ t) (scale : BlockScale t d e) (rk : w ≤ t^(splitSize t d))
    (dim : d ≤ t^300001) :
    PulseCut t d w (t^12802) (digitRank t e) (digitBase t e) (t^(e-2))
      (tower t 12) (tower t 20460)⁻¹ (tower t 12802)⁻¹ (tower t 20710)⁻¹ := by
  obtain ⟨x,y,u⟩ := pulse_parameters big dim
  obtain ⟨a,b⟩ := digit_dimensions big scale rk
  exact ⟨inv_pos.mpr (tower_pos _ _),
    inv_anti₀ (tower_pos _ _) (tower_mono big (by decide)),
    inv_le_one_of_one_le₀ (tower_one _ _),(mul_inv_cancel₀ (tower_pos t 12802).ne').symm.le,
    inv_nonneg.mpr (tower_pos _ _).le,x,y,u,pulse_fourth big dim,
    pulse_digits big scale.lo scale.hi,a,b⟩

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Include all successive commutator letters in the digit cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


variable {h : ℕ}

def pulseLength (t e q j : ℕ) :=
  3*(16^(t^12802+1)*(2*orbitLength t q j)) * (digitRank t e*digitBase t e)

theorem pulse_factor (big : 6000001 ≤ t) : 16^(t^12802+1) ≤ 2^(t^12803) := by
  rw [show (16:ℕ)=2^4 by decide,← pow_mul]
  have v := pow_pos (by omega : 0 < t) 12802
  rw [pow_succ' t 12802]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 4*(t^12802+1) ≤ 8*t^12802) (Nat.mul_le_mul_right _ (by omega))

theorem pulse_upper (big : 6000001 ≤ t) (a₀ : 287395 ≤ e) (b₀ : e ≤ 300001) (q : ℕ)
    (step : j ≤ t^20450) :
    pulseLength t e q j ≤ 2^(t^20710)*(q+1) := by
  have a : 6*(digitRank t e*digitBase t e) ≤ 2^(t^12803) := by
    have v := tower_times big (tower_up big 3 (by decide) (by norm_num : (6:ℝ) ≤ 80000))
      (digit_count big b₀) (by decide : 3 < 12803) (by omega) (Nat.cast_nonneg _)
    unfold tower at v
    exact_mod_cast v
  have f : 16^(t^12802+1)*(6*(digitRank t e*digitBase t e)) ≤ 2^(t^12804) := by
    apply (Nat.mul_le_mul (pulse_factor big) a).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by decide) (by decide))
  refine le_trans ?_ ((Nat.mul_le_mul f (orbit_upper big q step)).trans ?_)
  · unfold pulseLength
    exact le_of_eq (by ring)
  rw [← Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide)))

theorem pulse_limit (big : 6000001 ≤ t) (a₀ : 287395 ≤ e) (b₀ : e ≤ 300001) (len : q ≤ 2^(t^287363)) (step : j ≤ t^20450) :
    2*pulseLength t e q j ≤ 2^(t^287375) := by
  have p : 1 ≤ (2:ℕ)^(t^287363) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^287363) := by omega
  refine (Nat.mul_le_mul_left 2 (pulse_upper big a₀ b₀ q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 20710 < 287364)
    (by decide : 287363 < 287364)
  have f : t^287364 + 2 ≤ t^287375 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 287364 < 287375) (by decide : 1 < 287375)
  omega

theorem pulse_width (big : 6000001 ≤ t) (a₀ : 287395 ≤ e) (b₀ : e ≤ 300001) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 20725)⁻¹) (step : j ≤ t^20450) :
    adjustedWidth t i h (pulseLength t e q j) ≤ (tower t 20710)⁻¹ := by
  have r : tower t 20725 ≤ ((↑(2^(t^287375):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 20725 ≤ 287375)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  have k : (↑(pulseLength t e q j):ℝ) ≤ tower t 20710*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast pulse_upper big a₀ b₀ q step
  have g : pulseLength t e q j * blockTrack t i h ≤ tower t 20710 * (2*(tower t 20725)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right k (track_positive big _ _).le).trans ?_
    rw [mul_assoc,add_mul,one_mul,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact small_margin (tower_big big _ (by decide)) (tower_raise big (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Fixed coarse and fine resolutions through all net comparisons. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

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
    (tower t 20460)⁻¹ ≤ fixedFine t :=
  (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 39 ≤ 20460))).trans
    (fixed_floor big _ le_rfl)

theorem fixed_columns (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 300001) :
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

theorem fixed_record (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 300001) :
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! No pair can violate the column estimate, even after allowing every commutator step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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


set_option exponentiation.threshold 1500000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

theorem Design.pulse_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^20450) :
    SmallPacking ((relatives S R)^(3*(16^(t^12802+1)*(2*orbitLength t q j))))
      (digitRank t e) (digitBase t e) (tower t 20710)⁻¹ := by
  intro F u f
  rw [← pow_mul] at u
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big scale.lo scale.hi d.length step) F u ?_)
    (digit_overflow big scale.lo scale.hi)
  intro V v W w ne
  exact (pulse_width big scale.lo scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)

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
    (step : j ≤ t^20450)
    (u : U ∈ (relatives S R)^orbitLength t q j)
    (v : V ∈ (relatives S R)^orbitLength t q j)
    (low : fixedFine t < separation U V) (near : separation U V ≤ 2*fixedR t) :
    GoodColumns J K Q (offset (U⁻¹*V)) ((tower t 4)⁻¹ * ‖offset (U⁻¹*V)‖) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300001 := Nat.cast_le.mpr p.dim
  have rr := fixed_columns big (dR_nonneg E) ed
  have x : ‖offset (U⁻¹*V)‖ = ‖op U-op V‖ := by rw [relative_norm,norm_sub_rev]
  have w := (fixed_width big).trans (low.le.trans (separation_le _ _))
  have g := (op_le_separation U V).trans
    ((mul_le_mul_of_nonneg_left near (sqrt_nonneg _)).trans rr.1)
  rw [← x] at w g
  obtain ⟨sm,fit⟩ := fixed_pairs big g
  refine (d.pulse_data scale p).control (pulse_cut big scale d.rank p.dim) (Ready.has_one p)
    (relatives_inv S R) (d.pulse_cap scale p step) ?_ ?_ w sm fit
    (inv_nonneg.mpr (tower_pos _ _).le)
  · intro z hz
    have m := orbit_poly big q j 0 (by decide)
    rw [pow_zero,one_mul] at m
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hz)
  rw [two_mul,pow_add]
  exact mul_mem_mul (word_inv (relatives_inv _ _) u) v

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Transfer good columns to both the difference and its adjoint and bound the missing corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
variable {P Q : Submodule ℝ E} {r s : ℝ}

theorem field_free_full (a : ScalarList J K) (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry (field_free a h)
  have w (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal a (u hy))
  refine perp_symmetry (sup_le (sup_le u ?_) (sup_le ?_ ?_))
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.2

theorem GoodColumns.perturb (v : GoodColumns J K Q A r) (b : ‖B-A‖ ≤ s) :
    GoodColumns J K Q B (r+s) := by
  intro x f n
  have i := add_le_add (v x f n) ((offLine_norm J K (B-A) n).trans b)
  unfold offLine at *
  have u := (norm_add_le _ _).trans i
  rw [← map_add,sub_apply,add_sub_cancel] at u
  exact u

theorem GoodColumns.unbase (a : GoodColumns J K Q (offset (U⁻¹*V)) (r * ‖offset (U⁻¹*V)‖))
    (u : ‖offset U‖ ≤ r) (v : ‖offset V‖ ≤ r) :
    GoodColumns J K Q (op V-op U) (2*r*‖op V-op U‖) ∧
    GoodColumns J K Q (adjoint (op V-op U)) (2*r*‖op V-op U‖) := by
  rw [← relative_norm,two_mul,add_mul]
  have e : op V - op U - offset (U⁻¹*V) = offset U * offset (U⁻¹*V) := by
    rw [offset,offset,sub_mul,one_mul,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]
  have q : ‖adjoint (op V-op U) + offset (U⁻¹*V)‖ ≤ r*‖offset (U⁻¹*V)‖ := by
    have f : adjoint (op V-op U) + offset (U⁻¹*V) =
        offset (U⁻¹*V) * (1-op V⁻¹) := by
      rw [map_sub,reverse_adj,reverse_adj,offset,mul_sub,mul_one,sub_mul,one_mul,← map_mul,
        mul_inv_cancel_right]
      abel
    rw [f]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev,shift_inverse,mul_comm]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  refine ⟨a.perturb (by
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))),?_⟩
  have l : GoodColumns J K Q (-adjoint (op V-op U)) (r*‖offset (U⁻¹*V)‖+r*‖offset (U⁻¹*V)‖) := by
    apply a.perturb
    rwa [sub_eq_add_neg,← neg_add,norm_neg]
  intro x f n
  simpa only [offLine,neg_apply,map_neg,norm_neg] using l x f n

theorem GoodColumns.left (a : ScalarList J K) (p : 0 ≤ r)
    (g : GoodColumns J K Q (adjoint A) r) (h : z ∈ forbidden J K Q) (w : ‖z‖ = 1) :
    ‖(forbidden J K Q)ᗮ.starProjection (A z)‖ ≤ r := by
  let P := forbidden J K Q
  refine unit_detect p (Pᗮ.starProjection_apply_mem _) ?_
  intro x hx n
  have u := inner_estimate (offLine J K (adjoint A) x) w.le
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    ← adjoint_inner_right,real_inner_comm]
  have l := u.trans (g x (field_free a hx) n)
  have k := perp_symmetry (field_free_full a hx) h
  rwa [offLine,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr k] at l

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Record the exceptional square and at most four coordinates from each good column. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

abbrev SquareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → P) × ((i : Fin (finrank ℝ Pᗮ)) →
    fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i))

def squareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    SquareRecord J K P :=
  (fun i => P.orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ P) i)),fun i =>
    (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto
      (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem square_record_sub (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    squareRecord J K P (A-B) = squareRecord J K P A - squareRecord J K P B := by
  apply Prod.ext
  · funext i
    exact map_sub P.orthogonalProjectionOnto _ _
  funext i
  exact map_sub (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto _ _

theorem square_record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖squareRecord J K P (op U)‖ ≤ 1 := by
  have h (T W : Submodule ℝ E) (i : Fin (finrank ℝ W)) :
      ‖T.orthogonalProjectionOnto (op U ((stdOrthonormalBasis ℝ W) i))‖ ≤ 1 := by
    apply (T.orthogonalProjectionOnto.le_opNorm (U ((stdOrthonormalBasis ℝ W) i))).trans
    rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ W).orthonormal.norm_eq_one,mul_one]
    exact T.orthogonalProjectionOnto_norm_le
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (h P P))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => h _ Pᗮ i))

theorem square_record_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (SquareRecord J K P) ≤ (finrank ℝ P)^2 + 4*finrank ℝ E := by
  unfold SquareRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  refine (Nat.add_le_add le_rfl (sum_le_sum fun i _ => line_rank_le J K
    ((stdOrthonormalBasis ℝ Pᗮ) i))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
  rw [mul_comm (finrank ℝ Pᗮ)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ Pᗮ.finrank_le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
