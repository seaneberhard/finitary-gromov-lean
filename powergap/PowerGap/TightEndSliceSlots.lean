/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndPhaseAverage
public import PowerGap.TightEndSliceEntries

/-! A commutator is small on the good subspace relative to the off-line displacement. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem SliceFit.delta (a : SliceFit P J U u h w) :
    ‖offset U - scaleMatrix J u‖ ≤ 2*h := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add a.bound a.norm)

theorem SliceFit.star (s : ScalarList J K) (a : SliceFit P J U u h w) :
    SliceNorm P (adjoint (offset U-scaleMatrix J u)) w :=
  a.action.flip (scalar_normal s a.centre u)

omit [FiniteDimensional ℝ E] in
theorem SliceFit.lie (a : SliceFit P J U u h w) (b : SliceFit P J V v h w) :
    lieDelta (offset U) (offset V) =
      lieDelta (offset U-scaleMatrix J u) (offset V-scaleMatrix J v) := by
  rw [lieDelta,lieDelta,sub_mul (offset U),sub_mul (offset V),mul_sub,mul_sub,mul_sub,mul_sub,
    scale_comm (offset_comm b.centre),scale_comm (offset_comm a.centre),scale_comm (scale_j J v)]
  abel

theorem SliceFit.lie_star (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    SliceNorm P (adjoint (lieDelta (offset U) (offset V))) (4*h*w) := by
  rw [a.lie b,lieDelta,map_sub,transpose_mul,transpose_mul]
  have c := (a.star s).mul ((adjoint.norm_map _).le.trans b.delta)
  have d := (b.star s).mul ((adjoint.norm_map _).le.trans a.delta)
  exact (c.sub d).mono (by ring_nf; exact le_rfl)

theorem SliceFit.lie_corner (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    CornerEntry P (lieDelta (offset U) (offset V)) (2*w^2) := by
  rw [a.lie b,lieDelta,two_mul,sq]
  exact (CornerEntry.product (a.star s) b.action).sub (CornerEntry.product (b.star s) a.action)

theorem SliceFit.commutator (s : ScalarList J K) (a : SliceFit P J U u h w)
    (b : SliceFit P J V v h w) :
    SliceNorm P (adjoint (offset (U*V*U⁻¹*V⁻¹))) (4*h*w) ∧
      SliceNorm P (offset (U*V*U⁻¹*V⁻¹)) (4*h*w) := by
  have e : SliceNorm P (adjoint (offset (U*V*U⁻¹*V⁻¹))) (4*h*w) := by
    rw [offset,shifted_commutator,transpose_mul,transpose_mul,
      reverse_adj,reverse_adj,inv_inv,inv_inv]
    have i := ((a.lie_star s b).mul (norm_op U)).mul (norm_op V)
    rwa [one_mul,one_mul] at i
  have i := e.flip (by rw [adjoint_adjoint]; exact (offset_normal _).symm)
  rw [adjoint_adjoint] at i
  exact ⟨e,i⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The sum of the transverse parts for a rotation and its adjoint gains the small global norm. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {u : ℂ}

theorem SliceFit.gram (s : ScalarList J K) (p : 0 ≤ w)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w) :
    SliceNorm (forbidden J K Q)ᗮ
      (adjoint (offset Y)*offset Y - adjoint (scaleMatrix J u)*scaleMatrix J u) (2*h*w) := by
  have e := a.action.mul ((adjoint.norm_map _).le.trans a.bound)
  have f := (a.star s).on_right a.norm p (scale_stable s Q _)
  have k := e.add f
  rw [map_sub,mul_sub,sub_mul,sub_add_sub_cancel] at k
  exact k.mono (by ring_nf; exact le_rfl)

theorem SliceFit.off_line (s : ScalarList J K) (p : 0 ≤ w)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w)
    (m : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1) :
    ‖offLine J K (offset Y) x + offLine J K (adjoint (offset Y)) x‖ ≤ 2*h*w := by
  let L := fieldLine J K x
  let B := scaleMatrix J u
  have e : Lᗮ.starProjection ((adjoint B*B) x) = 0 := by
    rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
    have k : fieldLine J K (B x) ≤ L := by
      have t : B x ∈ L := scale_in_line _ _ _ _
      obtain ⟨g,h⟩ := field_stable s x
      exact fieldLine_le.mpr ⟨t,g _ t,h _ t,g _ (h _ t)⟩
    rw [mul_apply_eq_comp]
    change adjoint (scaleMatrix J u) (B x) ∈ L
    rw [scale_adj (field_skew s).1]
    exact k (scale_in_line _ _ _ _)
  have g := (Lᗮ.norm_starProjection_apply_le _).trans
    ((a.gram s p).unit (field_in_slice s m) n)
  have i : adjoint (offset Y)*offset Y = -(offset Y + adjoint (offset Y)) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,mul_sub,← map_mul,inv_mul_cancel,
      map_one,mul_one,one_mul]
    abel
  change ‖Lᗮ.starProjection ((adjoint (offset Y)*offset Y - adjoint B*B) x)‖ ≤ _ at g
  rw [sub_apply,map_sub,e,sub_zero,i,neg_apply,map_neg,norm_neg,add_apply,map_add] at g
  exact g

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The cubic remainder in a paired commutator entry is proportional to the square of the column error. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {u v : ℂ} {q : ℝ}

theorem CornerEntry.times_inverse (s : ScalarList J K)
    (f : CornerEntry (forbidden J K Q)ᗮ A q) (pq : 0 ≤ q)
    (a : SliceNorm (forbidden J K Q)ᗮ (adjoint A) r)
    (b : SliceFit (forbidden J K Q)ᗮ J U u h w) :
    CornerEntry (forbidden J K Q)ᗮ (A*offset U⁻¹) (r*w+q*h) := by
  have i := b.inverse s
  exact f.right pq a i.action i.norm (scale_stable s Q _)

theorem SliceFit.cubic (s : ScalarList J K) (l : h ≤ 1)
    (a : SliceFit (forbidden J K Q)ᗮ J U u h w)
    (b : SliceFit (forbidden J K Q)ᗮ J V v h w) :
    CornerEntry (forbidden J K Q)ᗮ
      (offset (U*V*U⁻¹*V⁻¹)-lieDelta (offset U) (offset V)) (18*h*w^2) := by
  let D := lieDelta (offset U) (offset V)
  have e : CornerEntry (forbidden J K Q)ᗮ D (2*w^2) := a.lie_corner s b
  have f := a.lie_star s b
  have i : CornerEntry (forbidden J K Q)ᗮ (D*offset U⁻¹) (6*h*w^2) :=
    (e.times_inverse s (by positivity) f a).mono (by ring_nf; exact le_rfl)
  have m : CornerEntry (forbidden J K Q)ᗮ (D*op U⁻¹) (8*w^2) := by
    have k := i.add e
    rw [offset,mul_sub,mul_one,sub_add_cancel] at k
    exact k.mono (by linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg w)])
  have j : SliceNorm (forbidden J K Q)ᗮ (adjoint (D*op U⁻¹)) (4*h*w) := by
    rw [transpose_mul,reverse_adj,inv_inv]
    simpa only [one_mul] using f.mul (norm_op U)
  have t := m.times_inverse s (by positivity) j b
  have k := (t.add i).mono (show 4*h*w*w+8*w^2*h+6*h*w^2 ≤ 18*h*w^2 by
    ring_nf; exact le_rfl)
  have z : offset (U*V*U⁻¹*V⁻¹)-D = D*op U⁻¹*offset V⁻¹+D*offset U⁻¹ := by
    change op (U*V*U⁻¹*V⁻¹)-1-D = _
    rw [shifted_commutator]
    change D*op U⁻¹*op V⁻¹-D = _
    rw [offset,offset,mul_sub,mul_sub,mul_one,mul_one,sub_add_sub_cancel]
  rw [z]
  exact k

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Mixed Gram comparison with the error measured relative to the detected column. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {q : ℝ} {a c : E} {μ : Law E}

theorem gram_relative (μ : Law E) (cl : ‖a‖*‖a+c‖ ≤ q) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*(2*twoDraw μ (fun R S => ⟪R.symm a,S.symm c⟫^2)+2*q^2) := by
  refine (drawn_gram μ a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let f (R S : Rot E) := 2*⟪R.symm a,S.symm c⟫^2+2*q^2
  have b (R S : Rot E) : ⟪R.symm a,S.symm a⟫^2 ≤ f R S := by
    have t := norm_inner_le_norm (𝕜 := ℝ) (R.symm a) (S.symm (a+c))
    rw [Real.norm_eq_abs, R.symm.norm_map, S.symm.norm_map] at t
    have u := t.trans cl
    rw [map_add,inner_add_right] at u
    have j := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at j
    unfold f
    nlinarith only [j,sq_nonneg (⟪R.symm a,S.symm a⟫+2*⟪R.symm a,S.symm c⟫)]
  refine (two_draw_le (g := f) μ (fun R _ S _ => b R.2 S.2)).trans_eq ?_
  have l (Z : Rot E → ℝ) :
      μ.mean (fun X => 2*Z X+2*q^2) = 2*μ.mean Z + 2*q^2 := by
    rw [Law.mean_add,Law.mean_const]
    simp only [Law.mean,smul_eq_mul,mul_sum,mul_left_comm (2:ℝ)]
  unfold f twoDraw
  simp_rw [l]

def SliceOrbit (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (μ : Law E)
    (Y : Rot E) (h w : ℝ) :=
  ∀ r ∈ μ.atoms, ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J (r.2⁻¹*Y*r.2) u h w

theorem SliceOrbit.estimate (o : SliceOrbit J K Q μ Y h w) (s : ScalarList J K)
    (l : h ≤ 1) (b : 18*h*w^2 ≤ q) (p : LinePair J K Q x z)
    (m : ∀ r ∈ μ.atoms, ∀ t ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 t.2)) q) :
    twoDraw μ (fun R S => bracketEntry (offset Y) (offset Y) x z R S ^ 2) ≤
      (2*q)^2 := by
  refine (two_draw_le μ (g := fun _ _ => (2*q)^2) ?_).trans_eq ?_
  · intro r hr t ht
    obtain ⟨u,a⟩ := o r hr
    obtain ⟨v,d⟩ := o t ht
    have j := (a.cubic s l d).unit (field_in_slice s p.first) (field_in_slice s p.second)
      p.left p.right
    have k := m r hr t ht x z p
    rw [sub_apply,inner_sub_left] at j
    have l₁ : offset (r.2⁻¹*Y*r.2) = back r.2 (offset Y) := shift_back r.2 Y
    have l₂ : offset (t.2⁻¹*Y*t.2) = back t.2 (offset Y) := shift_back t.2 Y
    rw [l₁,l₂] at j
    change |⟪offset (pulse Y r.2 t.2) x,z⟫ - bracketEntry (offset Y) (offset Y) x z r.2 t.2| ≤ _ at j
    refine (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    rw [abs_sub_comm] at j
    have e := (abs_sub_abs_le_abs_sub _ _).trans (j.trans b)
    linarith only [e,k]
  · simp only [twoDraw,Law.mean_const]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Fourth moment obstruction with precision set by the off-line displacement. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {q : ℝ} {μ : Law E} {t : ℕ} {u : ℂ}

theorem relative_fourth (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w) (b : h ≤ 1)
    (o₁ : SliceOrbit J K Q μ Y h w) (p : 0 ≤ w)
    (g : 18*h*w^2 ≤ q) (na : ‖offLine J K (offset Y) x‖ ≤ w)
    (l : MomentLaw μ t Q J K) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (d : 12*(finrank ℝ Q+20) < finrank ℝ E)
    (e : 8*(dR E)^6*(tower t 493810)⁻¹ ≤ q^2)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q) :
    ‖offLine J K (offset Y) x‖^4 ≤ (finrank ℝ E:ℝ)*
       (10*((finrank ℝ E:ℝ)^2+1)^4 + 2)*q^2 := by
  have hp := (norm_nonneg _).trans a.bound
  let a₀ := offLine J K (offset Y) x
  let c₀ := offLine J K (adjoint (offset Y)) x
  let F (R S : Rot E) := ⟪R.symm a₀,S.symm c₀⟫^2
  have pf : twoDraw μ F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(5*q^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr u hu
    obtain ⟨x₀,z₀,U,V,i,j,k,y⟩ := mixed_witness s f n (offset Y) r.2 u.2 d
    refine ⟨_,_,_,_,y,(shift_bracket l j k o (a.bound.trans b) i.left.le i.right.le).trans ?_⟩
    have z := o₁.estimate s b g i m
    linarith only [z,e]
  have j := a.off_line s p f n
  have k : ‖a₀‖*‖a₀+c₀‖ ≤ q := by
    refine (mul_le_mul na j (norm_nonneg _) p).trans (le_trans ?_ g)
    linarith only [mul_nonneg hp (sq_nonneg w)]
  refine (gram_relative μ k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 2*twoDraw μ F + 2*q^2 ≤ _
  linarith only [pf]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Two extra conjugating letters suffice to control every sampled commutator and its conjugates. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

def ConjugateFit (S : Finset (Rot E)) (J K : E →L[ℝ] E) (Q : Submodule ℝ E)
    (Y : Rot E) (h w : ℝ) : Prop :=
  ∀ V ∈ S^2, ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J (V⁻¹*Y*V) u h w

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.base (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h w := by
  simpa only [inv_one,one_mul,mul_one] using f 1 (one_mem_pow one)

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.orbit (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S) : SliceOrbit J K Q μ Y h w := by
  intro r hr
  apply f
  rw [sq]
  simpa using mul_mem_mul (short r hr) one

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem pulse_conjugate (Y U V Z : Rot E) :
    Z⁻¹*pulse Y U V*Z = pulse Y (U*Z) (V*Z) := by
  unfold pulse
  group

theorem ConjugateFit.small (f : ConjugateFit S J K Q Y h w)
    (s : ScalarList J K) (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    SliceNorm (forbidden J K Q)ᗮ (offset (Z⁻¹*pulse Y U V*Z)) (4*h*w) := by
  rw [pulse_conjugate]
  obtain ⟨_,a⟩ := f (U*Z) (by rw [sq]; exact mul_mem_mul u z)
  obtain ⟨_,c⟩ := f (V*Z) (by rw [sq]; exact mul_mem_mul v z)
  exact (a.commutator s c).2

omit [FiniteDimensional ℝ E] in
theorem pulse_short (one : 1 ∈ S) (sym : S⁻¹ = S) (yn : Y ∈ S^n) {N : ℕ} (len : n+2 ≤ N)
    (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    Z⁻¹*pulse Y U V*Z ∈ S^(16*N) := by
  rw [pulse_conjugate]
  have yy : Y ∈ S^N := pow_subset_pow_right one (by omega : n ≤ N) yn
  have g {W : Rot E} (a : W ∈ S) : W*Z ∈ S^N := by
    have x : W*Z ∈ S^2 := by rw [sq]; exact mul_mem_mul a z
    exact pow_subset_pow_right one (by omega : 2 ≤ N) x
  exact pulse_word one sym yy (g u) (g v)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Quantitative hypotheses ensuring that the binary product test applies to a detected direction. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

structure SliceRoom (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b ε δ q : ℝ) : Prop where
  small : h ≤ 1/4
  positive : 0 < ζ
  precision : 18*h*(26*ζ)^2 ≤ q
  price : b*q ≤ ζ^2
  gram : 8*(dR E)^6*(tower t 493810)⁻¹ ≤ q^2
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  moment : dR E^8*(tower t 493810)⁻¹ ≤ ε^2
  tolerance : 0 ≤ δ
  digits : δ+2*((k*m:ℕ)*(4*h*(26*ζ)))^2 ≤ ε
  entry : √(dR E)*(2*ε) ≤ q

variable [Nontrivial E]

theorem SliceRoom.pair (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ) (u : U ∈ S) (v : V ∈ S) :
    OnPairs J K Q (offset (pulse Y U V)) q := by
  obtain ⟨_,g⟩ := f.base one
  have h₁ := (norm_nonneg _).trans g.bound
  have z := a.positive
  have norm := (pulse_bounds g.bound U V).1
  have ep := (le_trans (add_nonneg a.tolerance
    (mul_nonneg (by norm_num) (sq_nonneg _))) a.digits)
  have fee := a.slots
  have w := relative_slice_rigidity (P := (forbidden J K Q)ᗮ)
    (U := pulse Y U V) p.moment p.order p.scalar a.plane
    (by rwa [orthogonal_orthogonal]) a.moment ep (one_mem_pow one) cap a.tolerance
    (fun r hr => pulse_short one sym yn len u v (short r hr))
    (fun r hr => f.small p.scalar u v (short r hr))
    (norm.trans (by nlinarith only [h₁,a.small])) (by positivity) a.digits
  exact fun x y d => (w x y d).trans a.entry

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The two errors and the product separation fit simultaneously at relative precision. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {b x y δ ζ : ℝ}

theorem slice_precision (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1) (x : ℝ) :
    18*h*(26*x)^2 ≤ x^2/b := by
  have pb : 0 < b := by linarith only [lo]
  have i : (12168:ℝ) ≤ b^3 := (by norm_num : (12168:ℝ) ≤ 32^3).trans
    (pow_le_pow_left₀ (by norm_num) lo 3)
  rw [le_div_iff₀ pb]
  calc
    _ = (h*b*x^2)*12168 := by ring
    _ ≤ (h*b*x^2)*b^3 := mul_le_mul_of_nonneg_left i (by positivity)
    _ = h*b^4*x^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) limit

theorem slice_digit_room (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1)
    (y₀ : 0 ≤ y) (cost : y ≤ b) (tiny : 2*δ*b^2 ≤ x^2) :
    δ+2*(y*(4*h*(26*x)))^2 ≤ x^2/b^2 := by
  have pb : 0 < b := by linarith only [lo]
  have i : (208:ℝ) ≤ b^2 := (by norm_num : (208:ℝ) ≤ 32^2).trans
    (pow_le_pow_left₀ (by norm_num) lo 2)
  have l : 208*y*h*b ≤ 1 := by
    refine le_trans ?_ limit
    have k := mul_le_mul_of_nonneg_right (mul_le_mul i cost y₀ (sq_nonneg _))
      (show 0 ≤ h*b by positivity)
    convert k using 1 <;> ring
  have m := mul_le_of_le_one_left (sq_nonneg x)
    ((pow_le_pow_left₀ (by positivity) l 2).trans_eq (one_pow 2))
  rw [le_div_iff₀ (by positivity : 0 < b^2)]
  linarith only [m,tiny]

theorem slice_entry_cost {d : ℝ} (p : 0 ≤ d) (lo : 0 < b) (dim : 4*d ≤ b^2) (x : ℝ) :
    √d*(2*(x^2/b^2)) ≤ x^2/b := by
  have a : √d*2 ≤ b := le_of_sq_le_sq (by
    rw [mul_pow,Real.sq_sqrt p]; linarith only [dim]) lo.le
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x^2/b^2)).trans_eq ?_
  field_simp

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform choice of tolerances for all larger transverse displacements. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

structure SliceLimit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b δ : ℝ) : Prop where
  pos : 0 ≤ h
  low : 32 ≤ b
  dim : 4*dR E ≤ b^2
  size : (↑(k*m):ℝ) ≤ b
  limit : h*b^4 ≤ 1
  test : 0 < ζ
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  gram : 8*(dR E)^6*(tower t 493810)⁻¹*b^2 ≤ ζ^4
  moment : dR E^8*(tower t 493810)⁻¹*b^4 ≤ ζ^4
  tolerance : 0 ≤ δ
  resolution : 2*δ*b^2 ≤ ζ^2

theorem SliceLimit.valid (s : SliceLimit E Q J K t n k m h ζ b δ)
    (a : ℝ) (p : ζ ≤ a) : ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q := by
  have u := s.pos
  have i : 0 < b := lt_of_lt_of_le (by norm_num) s.low
  have j := s.test.trans_le p
  have g := pow_le_pow_left₀ s.test.le p 4
  refine ⟨a^2/b^2,a^2/b,?_,j,slice_precision u s.low s.limit _,?_,?_,
    s.plane,s.slots,?_,s.tolerance,
    slice_digit_room u s.low s.limit (by positivity) s.size
      (s.resolution.trans (pow_le_pow_left₀ s.test.le p 2)),
    slice_entry_cost (dR_nonneg E) i s.dim _⟩
  · have b₁ : 4 ≤ b^4 := (by norm_num : (4:ℝ) ≤ 32^4).trans
      (pow_le_pow_left₀ (by norm_num) s.low 4)
    linarith only [s.limit,mul_le_mul_of_nonneg_left b₁ u]
  · field_simp; exact le_rfl
  · rw [div_pow,le_div_iff₀ (by positivity : 0 < b^2),← pow_mul,show (2:ℕ)*2=4 by decide]
    exact s.gram.trans g
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (b^2)^2),← pow_mul,← pow_mul,
    show (2:ℕ)*2=4 by decide]
  exact s.moment.trans g

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An off-line column cannot dominate all its conjugates when the packing estimate is strong enough. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E]

theorem SliceRoom.excludes (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (eq : ‖offLine J K (offset Y) x‖ = ζ) : False := by
  obtain ⟨_,g⟩ := f.base one
  have z := a.positive
  have h₀ : 0 < h := z.trans_le (eq.symm.le.trans ((offLine_norm _ _ _ u).trans g.bound))
  have r : 0 < q := lt_of_lt_of_le (by positivity) a.precision
  have y := relative_fourth p.scalar l u g (a.small.trans (by norm_num)) (f.orbit one short)
    (by positivity) a.precision (by rw [eq]; linarith only [z])
    p.moment p.order p.dim a.gram
    (fun i hi j hj => a.pair p one sym f short yn len cap (short i hi) (short j hj))
  rw [eq] at y
  have b₁ := p.base
  have k₁ := pow_le_pow_left₀ (show 0 ≤ b*q from mul_nonneg (by linarith only [b₁]) r.le)
    a.price 2
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide] at k₁
  have k₂ := mul_lt_mul_of_pos_right p.large (pow_pos r 2)
  have z₀ : 0 ≤ (finrank ℝ E:ℝ)*(((finrank ℝ E:ℝ)^2+1)^4)*q^2 := by positivity
  linarith only [k₁,k₂,y,z₀]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A finite doubling argument chooses a conjugate with large relative displacement. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E] {N : ℕ}

theorem slice_iteration (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (valid : ∀ a ≥ ζ, ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q)
    (len : L+4*j+2 ≤ N) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (lo : ζ ≤ ‖offLine J K (offset Y) x‖)
    (rise : h < 2^j*‖offLine J K (offset Y) x‖) : False := by
  induction j generalizing L Y x with
  | zero =>
    rw [pow_zero,one_mul] at rise
    exact rise.not_ge ((offLine_norm _ _ _ u).trans bound)
  | succ j ih =>
    let a := ‖offLine J K (offset Y) x‖
    obtain ⟨ε,q,g⟩ := valid a lo
    refine g.excludes p one sym ?_ short yn (by omega : L+2 ≤ N) cap l u rfl
    intro V v
    have vo : V⁻¹*Y*V ∈ S^(L+4) := by
      have i := mul_mem_mul (mul_mem_mul (word_inv sym v) yn) v
      rw [← pow_add,← pow_add,show 2+L+2 = L+4 by omega] at i
      exact i
    have b₁ : ‖offset (V⁻¹*Y*V)‖ ≤ h := by
      rw [offset,shift_back]
      exact (back_bound _ _).trans bound
    have test : GoodColumns J K Q (offset (V⁻¹*Y*V)) (2*a) := by
      intro y m v₁
      by_contra! bad
      have i : a ≤ 2*a := by unfold a; linarith only [norm_nonneg (offLine J K (offset Y) x)]
      refine ih (by omega : L+4+4*j+2 ≤ N) vo b₁ m v₁ (lo.trans (i.trans bad.le)) ?_
      rw [pow_succ,mul_assoc] at rise
      exact rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity))
    have dim := p.dim
    rw [show 26*a = 13*(2*a) by ring]
    exact test.fit_rotation p.scalar (by unfold a; positivity) (by omega) b₁ (central _ _ vo)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform scalar estimate on a fixed large subspace for all short rotations close to the identity. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E] {N : ℕ}

theorem PulseData.relative_control (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    GoodColumns J K Q (offset Y) ζ := by
  intro x f u
  by_contra! bad
  exact slice_iteration p one sym short central cap a.valid len yn bound f u bad.le
    (rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity)))

theorem PulseData.relative_fit (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h (13*ζ) := by
  have f := p.relative_control a one sym short central cap len rise yn bound
  have g := p.dim
  exact f.fit_rotation p.scalar a.test.le (by omega) bound (central _ _ yn)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A polynomial base suffices for the restricted commutator estimates. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

theorem slice_base (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 18000000)^2 := by
  have u : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr dim
  have w : (d:ℝ)^2+1 ≤ power t 6000003 := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
    rw [sq (power _ _),power_mul] at e
    linarith only [e,power_one big 6000002,
      power_gain big (by decide : 6000002 < 6000003) (by norm_num : (2:ℝ) ≤ 6000001)]
  have v : 52*((d:ℝ)^2+1)^4+2 ≤ power t 24000013 := by
    have f := pow_le_pow_left₀ (by positivity) w 4
    rw [show (4:ℕ) = 2*2 by decide,pow_mul (power _ _),sq (power _ _),
      power_mul,sq (power _ _),power_mul] at f
    change ((d:ℝ)^2+1)^4 ≤ power t 24000012 at f
    linarith only [f,power_one big 24000012,
      power_gain big (by decide : 24000012 < 24000013) (by norm_num : (54:ℝ) ≤ 6000001)]
  refine (mul_le_mul u v (by positivity) (power_pos big _).le).trans_lt ?_
  rw [power_mul,sq,power_mul]
  have e := power_gain big (by decide : 27000014 < 36000000)
    (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [e,power_pos big 27000014]

theorem Design.slice_data (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K) :
    PulseData law t Q J K (power t 18000000) := by
  have g := d.pulse_data scale p
  exact ⟨p.units,d.moments,g.order,g.dim,
    le_trans (by norm_num) (power_big big _ (by decide)),slice_base big p.dim⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The exceptional directions leave enough space for the binary digits. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

omit [DecidableEq (Rot E)] in
theorem slice_slots (big : 6000001 ≤ t) (scale : BlockScale t (finrank ℝ E) e)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) (J K : E →L[ℝ] E) :
    2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ (t^(e-2))^2 := by
  have lo := scale.lo
  have room := scale.remaining
  have w : finrank ℝ (forbidden J K Q)*finrank ℝ E ≤ 4*digitRank t e := by
    refine (Nat.mul_le_mul ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ rank))
      scale.upto).trans ?_
    rw [Nat.mul_assoc,← pow_add,digitRank]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← pow_mul]
  refine (show 2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E)
    ≤ 18*digitRank t e by rw [Nat.mul_assoc 2]; omega).trans ?_
  refine (Nat.mul_le_mul_right _ (by omega : 18 ≤ t)).trans ?_
  rw [digitRank,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem slice_size (big : 6000001 ≤ t) (hi : e ≤ 3000001) :
    (↑(digitRank t e*2):ℝ) ≤ power t 18000000 := by
  apply Nat.cast_le.mpr
  rw [digitRank,mul_comm]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
