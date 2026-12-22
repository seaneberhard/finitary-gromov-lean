/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCountingBlock
public import PowerGap.ShorterGramMean
public import PowerGap.ShorterJetRoom
public import PowerGap.ShorterPhaseAverage
public import PowerGap.ShorterPlaneCommon
public import PowerGap.ShorterPowerSieve
public import PowerGap.ShorterSliceAlign
public import PowerGap.ShorterSliceComplex
public import PowerGap.ShorterSmallInitial
public import PowerGap.ShorterTermEnd
public import PowerGap.ShorterTermPrice

/-! Simultaneous descent for a family of errors, including errors from scalar rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  {C : Set (E →L[ℝ] E)} {D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def ActiveFamily (C : Set (E →L[ℝ] E)) (D : Finset (Rot E)) (m : ℕ) (ε : ℝ) (A : E →L[ℝ] E) :=
  ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ C, ‖W*op U*A‖ ≤ ε

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem ActiveFamily.blend (active : ActiveFamily C D (j+1) ε A) (v : V ∈ D) :
    ActiveFamily C D j ε (blend (op V*A*op V⁻¹) A) := by
  intro i hi U u W w
  apply blend_restrict _ (active i (by omega) U u W w)
  rw [mul_assoc W,← map_mul]
  exact active (i+1) (by omega) (U*V) (by rw [pow_succ]; exact mul_mem_mul u v) W w

theorem ActiveFamily.smooth (active : ActiveFamily C D m ε A)
    (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 1) (close : ‖vec (A-1)‖^2 ≤ a) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧
      (∀ W ∈ C, ‖W*B‖ ≤ ε) ∧ ∀ U ∈ D, commError B U ≤ δ := by
  by_contra! bad
  have move (k : ℕ) (le : k ≤ m) : ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧ ActiveFamily C D (m-k) ε B ∧
      ‖vec B‖^2 + k*δ^2/4 ≤ finrank ℝ E := by
    induction k with
    | zero =>
      refine ⟨A,bound,close,active,?_⟩
      simpa using (vec_bound A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) bound))
    | succ k ih =>
      obtain ⟨B,b,g,z,f⟩ := ih (by omega)
      have eq (W : E →L[ℝ] E) (w : W ∈ C) : ‖W*B‖ ≤ ε := by
        have y := z 0 (Nat.zero_le _) 1 (by simp) W w
        rwa [map_one,mul_one] at y
      obtain ⟨U,u,d⟩ := bad B b g eq
      obtain ⟨j,t,h⟩ := conjugate_blend U B pos d
      rw [show m-k = m-(k+1)+1 by omega] at z
      refine ⟨_,j.trans b,t.trans g,z.blend u,?_⟩
      rw [Nat.cast_succ]
      linarith only [h,f]
  obtain ⟨B,_,_,_,p⟩ := move m le_rfl
  linarith only [p,many,sq_nonneg ‖vec B‖]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single scalar error is small on every translate of the initial subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

omit [Nontrivial E] in
theorem rotated_restriction (f : SliceNorm Qᗮ (op V-scaleMatrix J u) w)
    (s' : ScalarList J K) (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (p : 0 ≤ w) (c : Commute J (op U))
    (d : SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J v) w) :
    ‖(op V-scaleMatrix J u)*op U*Qᗮ.starProjection‖ ≤ 3*w := by
  have a : NearOn V (scaleMatrix J u) (finrank ℝ Q) w := ⟨Q,le_rfl,f⟩
  have y := ((a.pull_phase U c.eq).align_scale d s' dim).restrict (by positivity)
  have e : scaleMatrix J u * op U = op U * scaleMatrix J u := by
    rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,c.eq,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one]
  rw [← op_left U,← mul_assoc,mul_sub,← map_mul,← mul_assoc,
    mul_inv_cancel_left,map_mul,← e,← sub_mul] at y
  exact y

theorem good_displacement (Q : Submodule ℝ E) :
    ‖vec (Qᗮ.starProjection-1)‖^2 ≤ finrank ℝ Q := by
  have z := rows_bound Q 1
  rw [mul_one,norm_one,mul_one] at z
  rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,
    sub_right_comm,sub_self,vec_sub,norm_sub_rev,← vec_sub,sub_zero]
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans_eq (Real.sq_sqrt (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Smoothing simultaneously for the scalar errors and the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Cutting the averaged operator gives a common plane of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Accuracy budgets for one common subspace of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    3*(13*(tower t 564710)⁻¹) ≤ (tower t 556185)⁻¹ ∧
    4*(d:ℝ) < (↑(2^(t^556195):ℕ):ℝ)*((tower t 556185)⁻¹)^2 ∧
    (d:ℝ)*(tower t 12)⁻¹ ≤ 1/4 ∧
    cutError d (tower t 12)⁻¹ (tower t 556185)⁻¹ ≤ (tower t 556180)⁻¹ ∧
    (tower t 556185)⁻¹*((tower t 12)⁻¹)⁻¹*((tower t 12)⁻¹)⁻¹ ≤ (tower t 556180)⁻¹ := by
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
      slice_tower (f:=556185) (g:=564710) (k:=1) big
        (tower_up big _ (by decide) (by norm_num : (3:ℝ)*13 ≤ 80000))
        (tower_one _ _) zero_le_one (by decide) (by decide) (by omega)
  · rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
    refine lt_of_le_of_lt (tower_times big e
      (tower_raise big (by decide : 556185 < 556186) (by omega))
      (by decide : 8 < 556187) (by decide) (pow_nonneg (tower_pos _ _).le _)) ?_
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 556187 < 556195))
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num : (0:ℝ) < 4),
      one_mul,mul_comm]
    exact e.trans (tower_mono big (by decide))
  · have c := slice_tower (g:=556185) (f:=556180) (k:=1) big
      (g.trans (tower_mono big (by decide : 10 ≤ 12))) (le_refl (tower t 12))
      (tower_pos _ _).le (by decide) (by decide) (by omega)
    rw [pow_one] at c
    convert c using 1
    ring
  rw [mul_comm ((tower t 556185)⁻¹)]
  simpa only [pow_one] using
    slice_tower (g:=556185) (f:=556180) (k:=1) big
      (le_refl (tower t 12)) (le_refl (tower t 12)) (tower_pos _ _).le
      (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common almost invariant subspace on which small words act nearly as scalars. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (high : 5105015 ≤ 2*e) (step : j ≤ t^564650)
    {r : ℕ} (rr : r ≤ 32)
    (words : D ⊆ ((relatives S R)^orbitLength t q j)^r) (sub : F ⊆ D)
    (limit : ∀ V ∈ F, ‖offset V‖*(power t 18000000)^4 ≤ 1) :
    ∃ P : Submodule ℝ E, ScalarPlane D F J P (finrank ℝ Q) (tower t 556180)⁻¹ := by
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
    (r:=r) (m:=2^(t^556195)) (U:=U) (V:=V) (L:=k) (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) words km hu (sub hv)
  have t' := (mul_le_mul_of_nonneg_right (slice_offset_shift U V)
    (pow_nonneg (power_pos big _).le 4)).trans (limit V hv)
  have size := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2^(t^556195)+2^(t^556195)+1) rr) (4*t^564710)) 2)
  exact d.slice_word scale p high step (size.trans (slice_span_bound big)) w t'

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Enlarge the window for the outstanding word transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
      (D^orbitLength t q (j+t^555240))^8 := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_subset_pow_right one
  unfold orbitLength lastHorizon
  rw [← Nat.mul_assoc _ 8,Nat.mul_right_comm _ 8,Nat.mul_right_comm _ (q+1),← pow_add]
  exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (q+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (high : 5105015 ≤ 2*e)
    (step : j+t^555240 ≤ t^564650) :
    let T := (relatives S R)^orbitLength t q j
    let L := (T^8)^(lastHorizon t)
    ∃ P : Submodule ℝ E, ScalarPlane L (termSmall L t) J P (finrank ℝ Q) (termE t 556180) := by
  intro T L
  have w : L ⊆ ((relatives S R)^orbitLength t q (j+t^555240))^8 :=
    terminal_shift (t:=t) (q:=q) (j:=j) (Ready.has_one p)
  exact d.slice_common (j:=j+t^555240) (D:=L) (F:=termSmall L t) scale p high step
    (by decide : 8 ≤ 32) w (filter_subset _ _) (termSmall_fit (D:=L) (u:=t) big)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (light : Disc.AtLevel t 564000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (D^8)^(lastHorizon t), J*op Y = op Y*J)
    (pl : ScalarPlane ((D^8)^(lastHorizon t)) (termSmall ((D^8)^(lastHorizon t)) t)
      J P r (termE t 556180))
    (small : r ≤ t^h)
    (sub : b ⊆ D)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^2102999)*c.card := by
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (step : j+t^555240 ≤ t^564650)
    (seed : W ∈ (relatives S R)^orbitLength t q j)
    (light : Disc.AtLevel t 564000 W)
    (sub : b ⊆ (relatives S R)^orbitLength t q j)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^2102999)*c.card := by
  classical
  let := Ready.nontrivial p
  let T := (relatives S R)^orbitLength t q j
  let F' := (T^8)^(lastHorizon t)
  have one : 1 ∈ T := one_mem_pow (Ready.has_one p)
  have sym : T⁻¹ = T := by unfold T;rw [← inv_pow,relatives_inv]
  have high : 5105015 ≤ 2*e := (by decide : 5105015 ≤ 2*2666500).trans (Nat.mul_le_mul_left 2 size.high)
  obtain ⟨P,pl⟩ := d.boundary_plane scale p high step
  have centr (Y) (y : Y ∈ F') : J*op Y = op Y*J := by
    unfold F' T at y
    rw [← pow_mul,← pow_mul] at y
    exact word_central p.left y
  exact terminal_orbit_count (D:=T) size pilot p.scale one sym seed light p.units
    centr pl d.rank sub apart net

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

theorem final_split_square (e : ℕ) (lo : 2272999 ≤ e) :
    2*(Rotations.Shorter.splitAt e)+54 ≤ e+2102999 := by
  rw [splitAt_eq]
  omega

theorem final_flat (e : ℕ) (hi : 2666500 ≤ e) :
    2*min 282000 (max 1700 ((e-2102199)/2)) = 564000 := by
  omega

theorem final_split_cost (e : ℕ) (lo : 2666500 ≤ e) :
    2*(Rotations.Shorter.splitAt e)+564000+2 ≤ 2*e ∧
      2*(Rotations.Shorter.splitAt e)+2 ≤ e+2102900 := by
  rw [splitAt_eq]
  constructor <;> omega

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 5105005 ≤ 2439500+2102999+r)
    (room : z+t^r ≤ t^564649) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^2102999))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have room0 : z+t^r ≤ t^564650 := room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ww : r ≤ 564650 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room0)
  have el := reserveLevel p scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 2102999) (by omega) (by rw [scale.split_eq]; exact final_split_square e el) (by decide) ww z room0
  have r' := length_mono t q zj
  have l := jw.trans_le room0
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y : a.card ≤ 2^(finrank ℝ E*t^2102999)*b.card := by
    by_cases top : e < 2666500
    · exact u.fixed_orbit big scale top g.apart n
    have light := seed.2
    have hi' := scale.hi
    have len : powerLength t (finrank ℝ E) = 564000 := by
      rw [powerLength,scale.log_eq]; exact final_flat e (le_of_not_gt top)
    rw [len] at light
    have size : TerminalSize t (finrank ℝ E) e (splitSize t (finrank ℝ E)) := by
      have b := final_split_cost e (le_of_not_gt top)
      rw [scale.split_eq]
      exact ⟨big,le_of_not_gt top,hi',scale.lower,scale.upto,p.dim,b.1,b.2⟩
    have span : j+t^555240 ≤ t^564650 := by
      have a := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 555240 ≤ 564649)
      have m : 2*t^564649 ≤ t^564650 := by
        rw [pow_succ' t 564649]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact d.terminal_orbit scale p (pilot_scale p.scale) size span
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Two applications of the almost-invariant-vector argument at the longer scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    8/((2^(t^564300):ℕ):ℝ) ≤ ((tower t 564270)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 564270 < 564271) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*((2^(t^564260):ℕ):ℝ)*(tower t 564270)⁻¹)^2 ≤ 1 := by
  rw [tower_nat,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 564260 ≤ tower t 564261 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 564260).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 564270) (by decide : 2 ≠ 0))
  exact (mul_le_mul (cap big dim)
    ((pow_le_pow_left₀ (by have := tower_pos t 564260; positivity) a 2).trans
      (tower_raise big (by decide : 564261 < 564262) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < ((2^(t^564260):ℕ):ℝ)*((tower t 564240)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (cap big dim) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 564240 < 564241) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))


end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The light trace error survives compression at the selected exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (d:ℝ)*(power t K₁*(2*(tower t 564200)⁻¹)+power t K₁*(2*(tower t 564200)⁻¹)) +
      (160:ℝ)*power t a ≤ power t (a+1) := by
  have b := s.big
  have km := s.ranges
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u : 4*(d:ℝ)*power t K₁*(tower t 564200)⁻¹ ≤ 1 := by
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
    (d:ℝ)^2 * ((invPower t 15000005)⁻¹ * (9*(tower t 564200)⁻¹)) ≤
      (tower t 564190)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Selected dimension covers the required fraction and the translated phase cost fits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
    (t^564270+3)*2 ≤ t^(e+J₁-i) ∧ 20*d+(t^564270+3)*2 ≤ t^3000004 := by
  have z := s.big
  have y := s.stop
  have h := step z (by decide : 564270 < 3000001) (by decide : 8 ≤ 6000001)
  have u : 0 < t^564270 := pow_pos (by omega : 0 < t) _
  have v := s.hi
  have w := step z (by decide : 3000001 < 3000004) (by decide : 21 ≤ 6000001)
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 3000001 ≤ e+J₁-i)
  omega

theorem Parameters.charge (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    t^(e+J₁-i)+(t^564270+3)*2 ≤ d*t^(z₁) := by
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
end BGT.Gap.Power.Rotations.Shorter
end
