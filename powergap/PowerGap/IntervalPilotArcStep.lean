/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotArcWindow
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotCircleKernel
public import PowerGap.IntervalPilotDesignAscent
public import PowerGap.IntervalPilotKernelBase
public import PowerGap.IntervalPilotMixedEntry
public import PowerGap.IntervalPilotRayScore
public import PowerGap.IntervalPilotRotationMean
public import PowerGap.PilotPrelude

/-! Power differences factor into translated copies of a single aligned difference. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


omit [Nontrivial E] in
theorem phase_word (p : NearOn (U⁻¹*V) 1 r η)
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    (U^k)⁻¹ * V^k ∈ (C.filter (fun W => NearOn W 1 r η))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (filter _ C)]
    have a : (U^k)⁻¹*(U⁻¹*V)*U^k ∈ C.filter (fun W => NearOn W 1 r η) :=
      mem_filter.mpr ⟨s k (by omega),p.pull (U^k)⟩
    have b := mul_mem_mul a (ih (fun j hj => s _ (by omega)))
    rw [show ((U^k)⁻¹*(U⁻¹*V)*U^k)*((U^k)⁻¹*V^k) = (U^(k+1))⁻¹*V^(k+1) by
      rw [pow_succ' U,pow_succ' V];group] at b
    exact b

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem CoreBudget.long (z : CoreBudget E ε η δ H m r) (p : δ ≤ 1) :
    finrank ℝ E ≤ m := by
  have a : (finrank ℝ E:ℝ) ≤ m := by
    have v := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (pow_le_one₀ z.tol p (n := 2))
    linarith only [z.many,v,Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  exact_mod_cast a

theorem ArcControl.powers (g : ArcControl E C J K r η δ ρ)
    (small : δ ≤ 1) (km : k ≤ finrank ℝ E)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    separation (U^k) (V^k) ≤ ρ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  have lim := km.trans (z.long small)
  have e := ((p.subset (show B ⊆ C from filter_subset _ _)).words g.scalar b z.powers
    z.nn z.tiny z.few z.scale z.room z.dim w lim (phase_word a s)).2
  have nn := z.scale
  apply e.frame_close (by positivity) g.scale
  have le : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
    refine le_trans ?_ z.walk
    gcongr
  have h := g.fit
  unfold dR at *
  rw [Nat.cast_add] at h
  linarith only [le,h,Nat.cast_nonneg (α := ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (sq_nonneg (3*η))]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform power distances control the adjoint average without multiplying by the number of terms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {L : ℕ}

omit [FiniteDimensional ℝ E] in
theorem turn_power (U V : Rot E) (k : ℕ) : (turn V U)^k = turn (V^k) U := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,turn,turn,turn]
    group

omit [FiniteDimensional ℝ E] in
theorem motion_flat (l : 0 < L) (h : ∀ k < L, ‖(U^k) x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ δ := by
  have lp : (0:ℝ) < L := by positivity
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (s := range L) (fun i hi => h i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

theorem motion_conjugate (p : 0 < L)
    (h : ∀ k < L, separation ((turn W U)^k) ((turn W V)^k) ≤ δ) :
    ‖adAverage W L (point (U⁻¹*V))-point (U⁻¹*V)‖ ≤ δ := by
  unfold adAverage adSum
  simp only [map_pow adRot]
  refine motion_flat p (fun k hk => ?_)
  rw [← map_pow adRot,turn_relative,← turn_power,← turn_power]
  exact h k hk

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An orbit bound at a fixed coarse separation. A phase is recorded once for each conjugate. The same label works for all powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


variable {N L : ℕ}

theorem ArcControl.orbit (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (sm : δ ≤ 1) (p : 0 < L) (d : L ≤ finrank ℝ E)
    (m : Mesh J (a₀.image (turn W)) b₀)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, ∀ j < L,
      ((turn W U)^j)⁻¹ * ((turn W U)⁻¹ * turn W V) * (turn W U)^j ∈ C)
    (bound : ∀ U ∈ a₀, ∀ B : Finset a₀,
      (∀ V ∈ B, ‖adAverage W L (point (U⁻¹*V.val)) - point (U⁻¹*V.val)‖ ≤ ρ) →
      B.card ≤ N) :
    a₀.card ≤ N * (2^((l+3)*2)*b₀.card) := by
  obtain ⟨f,w⟩ := m.assign
  let F := fun X : a₀ => f (turn W X.val)
  let R := fun X : a₀ => (F X)⁻¹*turn W X.val
  have v (X : a₀) := w _ (mem_image_of_mem (turn W) X.property)
  have h (X : a₀) (_ : X ∈ univ) : R X ∈ C := by
    have y : F X ∈ a₀.image (turn W) := m.subset (v X).1
    obtain ⟨U,b,e⟩ := mem_image.mp y
    unfold R
    rw [← e]
    simpa using c U b X.val X.property 0 p
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (v X).2)
  have z : (univ.image u ×ˢ b₀).card ≤ 2^((l+3)*2)*b₀.card := by
    rw [card_product]
    exact Nat.mul_le_mul_right _ cost
  rw [← Fintype.card_coe,← Finset.card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_left N z)
  let code := fun X : a₀ => (u X,F X)
  refine card_le_mul_card_image_of_maps_to (f := code)
    (fun X _ => (show code X ∈ (univ.image u ×ˢ b₀) from
      mem_product.mpr ⟨mem_image_of_mem u (mem_univ X),(v X).1⟩)) _ ?_
  intro j _
  let B := univ.filter (fun X => code X = j)
  rcases eq_empty_or_nonempty B with e|ne
  · exact le_trans (congrArg Finset.card e).le (by simp)
  obtain ⟨X,hX⟩ := ne
  refine bound X X.property B (fun Y hY => motion_conjugate p (fun n hn => ?_))
  have e := (mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm
  have f' : F X = F Y := congrArg Prod.snd e
  have a := k X (mem_univ _) Y (mem_univ _) (congrArg Prod.fst e)
  unfold R at a
  rw [f',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at a
  exact g.powers sm (hn.le.trans d) a (fun i hi => c X X.property Y Y.property i (hi.trans hn))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Translated conjugators retain the thin-family property. This estimate applies both to the weighted opening and to ordinary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

variable {z : ℕ}

theorem Ready.mesh_count (p : Ready big i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (fit : ((Rotations.Interval.Pilot.splitAt e)+25)+l+l < e) (zlo : 54 ≤ z) (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (w : W ∈ (relatives S R)^orbitLength t q j)
    (m : Mesh J ((relatives S R)^orbitLength t q j) a₀)
    (o : Mesh J (a₀.image (turn W)) b₀)
    (bound : ∀ B : Finset a₀, ∀ F : a₀ → Rot E,
      SafeFamily t ((relatives S R)^gapSpan t q n) J B F →
      ThinFamily B F J →
      (∀ V ∈ B, ‖adAverage W L (point (F V)) - point (F V)‖ ≤ invPower t l) →
      B.card ≤ 2^(finrank ℝ E*t^z)) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z+1))*b₀.card := by
  let := Ready.nontrivial p
  have u := g.control big p.units (Ready.arc_access p q room) b fit
  have one := Ready.has_one p
  have sym := relatives_inv S R
  have a := m.thin u (fun _ x _ y => arc_diff big one sym (by omega) (m.subset x) (m.subset y))
  have s : (tower t 40)⁻¹ ≤ 1 := (inv_le_one₀ (tower_pos _ _)).mpr (tower_one _ _)
  refine le_trans (u.orbit (N := 2^(finrank ℝ E*t^z)) s pos len o
    (fun _ x _ y _ r => arc_power_twist big one sym (m.subset x) (m.subset y) w
      (r.trans_le (len.trans p.dim))) ?_) ?_
  · intro U _ B v
    refine bound B (fun V => U⁻¹*V.val) ?_ ?_ v
    · intro X _ Y _
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
      exact Ready.gap_orbit p room (m.subset X.property) (m.subset Y.property)
    intro X _ Y _ n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
    exact a _ X.property _ Y.property (fun e => n (Subtype.ext e))
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h := arc_price big (show 54 ≤ z+1 by omega) (finrank_pos (R := ℝ) (M := E))
  rw [Nat.add_sub_cancel] at h
  exact (Nat.add_le_add_left h _).trans (by
    rw [← two_mul,← mul_left_comm (finrank ℝ E),pow_succ' t z]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The exact cross term in a twisted product for a prescribed test matrix. -/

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

theorem ray_dot (P : Submodule ℝ E) (a b : Finset (Rot E)) :
    ⟪frame (rotMean b),frame (rayMean P a)⟫ =
      ⟪frame (rayMean P b),frame (rayMean P a)⟫ := by
  rw [rayMean,rayMean,ray_project Pᗮ (rotMean b) (rotMean a),
    ray_project Pᗮ _ (rotMean a),mul_assoc]
  have f : Pᗮ.starProjection * Pᗮ.starProjection = Pᗮ.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem _)
  rw [f]

theorem ray_mean_id (P : Submodule ℝ E) (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rayMean P a)⟫) = rayScore P a := by
  rw [mean_dot,ray_dot P a a,rayScore]
  exact real_inner_self_eq_norm_sq (frame (rayMean P a))

theorem ray_cross (a : Finset (Rot E)) (N : E →L[ℝ] E) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      ⟪frame (N*op U*adjoint N),frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  let D := rotMean a
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  simp_rw [w]
  rw [mean_linear,frame_inner,transpose_mul,transpose_mul,adjoint_adjoint,adj_op_inv]
  simp only [D,L,mul_assoc]
  rw [show N*(op U⁻¹*(adjoint N*(rotMean a*(op U*adjoint (rotMean a))))) =
      (N*op U⁻¹)*(adjoint N*(rotMean a*(op U*adjoint (rotMean a)))) by rw [mul_assoc],
    tau_comm (N*op U⁻¹)]
  simp only [mul_assoc]

def rayTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(⟪point p.1,frame (rayMean P a)⟫ + ⟪point p.2,frame (rayMean P a)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U (p.1*U*p.2⁻¹))⟫

theorem ray_test_mean (P : Submodule ℝ E) (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, rayTest P a U p) = 2*rayScore P a -
      2*⟪frame (rayMean P a*op U*adjoint (rayMean P a)),
        frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  rw [expect_product]
  simp only [rayTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,
    ray_mean_id,ray_cross]
  ring

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bounds for the cross term and the cost of restricting the conditional mean. -/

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

theorem ray_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X Y : H} {m p : ℝ} (mp : 0 ≤ m) (pp : 0 ≤ p)
    (small : 10^10*(m+p)^2 ≤ m) (z : ‖X‖^2 ≤ 4*m*(m+p)) (f : ‖Y‖^2 ≤ m+p) :
    2*⟪X,Y⟫ ≤ m/10000 := by
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm X Y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have l := mul_le_mul z f (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right small mp,l,sq_nonneg m]

theorem ray_cross_bound (h : a.Nonempty) (P : Submodule ℝ E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (2-1/10000)*rayScore P a ≤ 𝔼 p ∈ a ×ˢ a, rayTest P a U p := by
  have f := (ray_frame_right ((adjoint.norm_map _).le.trans (small_rotMean h))
    (rotMean a*op U))
  rw [frame_right] at f
  have z := ray_error (sq_nonneg _) ((sq_nonneg _).trans (ray_ratio P)) small mix
    (f.trans (ray_score_cost P h))
  rw [ray_test_mean P h]
  unfold rayScore
  linarith only [z]

theorem ray_shift_error (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    2*⟪frame (rotMean b*P.starProjection),frame (shifted (rayMean P a) U Z)⟫ ≤
      rayScore P a/10000 := by
  let N := rayMean P a
  have eq : ‖frame (shifted N U Z*P.starProjection)‖^2 =
      ‖frame (P.starProjection*op U*adjoint N)‖^2 := by
    rw [shifted,mul_assoc,mul_assoc,frame_left,← ray_frame_adjoint (N*(op U⁻¹*P.starProjection)),
      transpose_mul,transpose_mul,proj_adj,adj_op_inv,inv_inv]
  have b' := (ray_frame_left (small_rotMean h) _).trans (ray_ratio P)
  have v := ray_error (sq_nonneg ‖frame N‖) ((sq_nonneg _).trans (ray_ratio P)) small
    (eq.le.trans mix) (b'.trans (le_add_of_nonneg_left (sq_nonneg ‖frame N‖)))
  have l : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  rw [real_inner_comm,ray_project,mul_assoc,l] at v
  exact v

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An energy test after rounding a twisted product to its nearest center. -/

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

def rayFlatTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(⟪point X,frame (rayMean P a)⟫ + ⟪point X,frame (shifted (rayMean P a) U Z)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U Z)⟫

theorem ray_flat (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (𝔼 X ∈ b, rayFlatTest P a U Z X) ≤ rayScore P b + rayScore P a/10000 := by
  have z := ray_shift_error h P Z small mix
  have t := test_complete (frame (rayMean P b)) _ _ 1 (shifted_norm (rayMean P a) U Z).symm
  simp only [rayFlatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  rw [ray_dot P a b,ray_dot_split P (rotMean b) (shifted (rayMean P a) U Z)]
  change _ ≤ ‖frame (rotMean b * Pᗮ.starProjection)‖^2 + _
  change _ ≤ 1^2 * ‖frame (rotMean b * Pᗮ.starProjection)‖^2 at t
  unfold rayScore rayMean at *
  linarith only [z,t]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The score changes little when the two twisted products agree only on the translated good columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I]
variable {a b c : Finset (Rot E)}

theorem arc_ray_norm (p : a.Nonempty)
    (g : ∀ V ∈ a, ‖(op X - op Z)*op V*Pᗮ.starProjection‖ ≤ ε) :
    ‖(op X - op Z)*rayMean P a‖ ≤ ε := by
  rw [rayMean,rotMean,smul_mul_assoc,Finset.sum_mul,mul_smul_comm,Finset.mul_sum,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp only [← mul_assoc]
  have q := sum_le_sum g
  rw [sum_const,nsmul_eq_mul] at q
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans q) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by exact_mod_cast p.card_pos.ne') _)

theorem arc_shifted (U : Rot E) (p : ‖(op X - op Z)*B‖ ≤ ε) (k : ‖M‖ ≤ 1) :
    |⟪frame M,frame (shifted B U X)⟫-⟪frame M,frame (shifted B U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame M) (frame (shifted B U X)) (frame (shifted B U Z)),
    real_inner_comm]
  refine (inner_estimate _ ((frame_small M).trans k)).trans ?_
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans p

theorem arc_round (P : Submodule ℝ E) (h : a.Nonempty)
    (z : ‖(op (X*U*Y⁻¹) - op Z)*rayMean P a‖ ≤ ε) :
    rayTest P a U (X,Y) ≤ rayFlatTest P a U Z X + 4*ε := by
  have α := arc_shifted U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := arc_shifted U z (rayMean_small P h)
  simp only [rayTest,rayFlatTest]
  linarith only [(abs_le.mp β).1,(abs_le.mp α).2]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every twisted product has a rounded representative with small error on the current projected mean. -/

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

structure ArcOrbit (D : Finset (Rot E)) (t q j : ℕ) (P : Submodule ℝ E)
    (b c : Finset (Rot E)) : Prop where
  step : j < t^20450
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b 1
  net : ArcNet D t (orbitLength t q j) P c
  nonempty : 1 ∈ D → b.Nonempty

theorem ArcOrbit.round (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (v : ArcOrbit D t q j P b c) (u : U ∈ D^(2*q)) (sub : a ⊆ b) (ne : a.Nonempty) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ invPower t 200 ∧
        ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ invPower t 286199 := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, ArcRound D t (orbitLength t q j) P (x.1*U*x.2⁻¹) V := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,fun x hx => ⟨(z x hx).1,arc_ray_norm ne fun V hv =>
    (z x hx).2 V (v.words (sub hv))⟩⟩

theorem arc_fine (big : 6000001 ≤ t) : 2 * invPower t 200 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (invPower_tiny big (by decide)) (by norm_num)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use a phase-labelled mesh already in the opening window. -/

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

theorem opening_mesh_fit (lo : 287395 ≤ e) :
    (Rotations.Interval.Pilot.splitAt e+25)+(openIndex e+2)+(openIndex e+2) < e := by
  unfold Rotations.Interval.Pilot.splitAt openIndex openDim
  split <;> omega

theorem Design.arc_opening (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 6316 ∧ 2*v+287399 ≤ e+34 ∧ ∃ j < t^14102, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  let := Ready.nontrivial p
  obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have idx := openIndex_range e
  have top := start.hi
  have room : 0+t^14102 ≤ t^20450 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 14102 ≤ 20450)
  obtain ⟨j,_,step,a,c,g,f,hi⟩ := d.arc_window p scale
    (by unfold openPrice; omega : 587405 ≤ e+(openPrice e v)+14102)
    (by unfold openPrice; omega) 0 room (by simpa [gapSpan,openingSpan] using none :
      NoStart t e ((relatives s₀ R)^gapSpan t q (0+t^14102)) J)
  have l : j < t^14102 := by simpa using step
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z : W ∈ (relatives s₀ R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) (length_mono t q (Nat.zero_le j)) w
  have y : a.card ≤ 2^(finrank ℝ E*t^(openPrice e v))*b.card := by
    have len : t^(2*v) ≤ finrank ℝ E :=
      (Nat.pow_le_pow_right (by omega) (by omega : 2*v ≤ e)).trans scale.lower
    refine le_trans (Ready.mesh_count (l := openIndex e+2) (z := (openPrice e v-10)+4)
      p arc l.le none (opening_mesh_fit arc.lo) (by unfold openPrice; omega) (pow_pos (by omega) _) len z g n ?_) ?_
    · intro B F safe thin moved
      have u : finrank ℝ E ≤ t^(openDim e) := by
        unfold openDim
        rcases le_total 300001 (max 289549 (e+1)) with h|h
        · rw [min_eq_left h]; exact arc.max
        rw [min_eq_right h]
        exact arc.upto.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      obtain ⟨P,rank,cut⟩ := start.cut (e := e) big u
      exact SafeFamily.fixed_count lo start.hi safe big arc p.units none thin cut rank moved
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by unfold openPrice; omega))))
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨v,lo,start.hi,sharp,j,l,b,c,⟨step.trans_le room,?_,n.apart,f,fun _ => ne⟩,?_,?_⟩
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first coordinate identifies each pair after coarse rounding, and the score only uses the projected estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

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
      rayScore P ((bucket a g Z).image Prod.fst) + rayScore P a/10000 + 4*ε) := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The fibre estimate with separate error tolerances for injectivity and for the score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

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
      (1999/1000)*rayScore P a ≤ rayScore P b := by
  have trial := ray_cross_bound h P small ((le_add_of_nonneg_right (sq_nonneg _)).trans mix)
  have cell := arc_bucket far fine small ((le_add_of_nonneg_left (sq_nonneg _)).trans mix) cl
  let y := (2-1/2000)*rayScore P a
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Conditional means on coarse conjugacy representatives. -/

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

theorem Design.arc_step (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card)
    (start : 10^6*invPower t 286199 ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      (1999/1000)*rayScore P a ≤ rayScore P f := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
