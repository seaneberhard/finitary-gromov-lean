/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShiftedArcNet
public import PowerGap.ShiftedCountingBlock
public import PowerGap.ShiftedOpeningSafe
public import PowerGap.ShiftedRayScore
public import PowerGap.ShiftedSquareCount
public import PowerGap.ShiftedSummandActions
public import PowerGap.ShiftedTraceClip

/-! Telescope with an arbitrary bound on the terminal mesh. The crude version needs only ambient dimension and the fine cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

theorem Design.terminal_crude (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5171005 ≤ e+k+m)
    (room : j ≤ t^459650) (mesh : Mesh J ((relatives S R)^orbitLength t q j) b₀) :
    b₀.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  let := Ready.nontrivial p
  have low : fixedR t ≤ 1 := dyadic_small _ _
  refine local_window_cap (v:=5171004) big scale.upto scale.lower fee
    (fun U x V y uv => low.trans_lt (mesh.apart U x V y uv)) ?_
  refine p.cap _ (orbit_limit big d.length room) _ mesh.subset ?_
  intro U x V y uv
  exact ((fixed_margin big p.index p.stage d.error room).trans low).trans_lt
    ((mesh.apart U x V y uv).trans_le (separation_le U V))

theorem Design.telescope_mesh (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (low : 54 ≤ k) (z : ℕ)
    (fee : ∀ b : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (z+t^m)) b →
      b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m))
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost := fee _ (hf _)
  obtain ⟨v,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^m) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  rw [← add_assoc] at c
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have b' : Mesh J ((relatives S R)^(32*orbitLength t q (z+v))) (f (z+v+1)) :=
    by rw [← orbit_succ]; exact hf _
  obtain ⟨a,w,hc⟩ := d.arc_net p g (by omega : z+v ≤ z+t^m) b b'
  refine ⟨z+v,by omega,by omega,f (z+v),a,hf _,w,?_⟩
  refine hc.trans ((Nat.mul_le_mul_left _ c).trans ?_)
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have r := arc_price big low (finrank_pos (R := ℝ) (M := E))
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← two_mul,← mul_left_comm (finrank ℝ E)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5171005 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^459650)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  exact d.telescope_mesh p scale low z (fun _ => d.terminal_crude p scale fee room) b

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Translated conjugators retain the thin-family property. This estimate applies both to the weighted opening and to ordinary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

variable {z : ℕ}

theorem Ready.mesh_count (p : Ready big i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (fit : ((Rotations.Shifted.splitAt e)+25)+l+l < e) (zlo : 54 ≤ z) (pos : 0 < L) (len : L ≤ finrank ℝ E)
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
end BGT.Gap.Power.Rotations.Shifted
end

/-! The exact cross term in a twisted product for a prescribed test matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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
end BGT.Gap.Power.Rotations.Shifted
end

/-! Bounds for the cross term and the cost of restricting the conditional mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

theorem ray_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X Y : H} {m p : ℝ} (mp : 0 ≤ m) (pp : 0 ≤ p)
    (small : 10^10*(m+p)^2 ≤ m) (z : ‖X‖^2 ≤ 4*m*(m+p)) (f : ‖Y‖^2 ≤ m+p) :
    2*⟪X,Y⟫ ≤ m/20000 := by
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm X Y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have l := mul_le_mul z f (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right small mp,l,sq_nonneg m]

theorem ray_cross_bound (h : a.Nonempty) (P : Submodule ℝ E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (2-1/20000)*rayScore P a ≤ 𝔼 p ∈ a ×ˢ a, rayTest P a U p := by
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
      rayScore P a/20000 := by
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
end BGT.Gap.Power.Rotations.Shifted
end

/-! An energy test after rounding a twisted product to its nearest center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

def rayFlatTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(⟪point X,frame (rayMean P a)⟫ + ⟪point X,frame (shifted (rayMean P a) U Z)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U Z)⟫

theorem ray_flat (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (𝔼 X ∈ b, rayFlatTest P a U Z X) ≤ rayScore P b + rayScore P a/20000 := by
  have z := ray_shift_error h P Z small mix
  have t := test_complete (frame (rayMean P b)) _ _ 1 (shifted_norm (rayMean P a) U Z).symm
  simp only [rayFlatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  rw [ray_dot P a b,ray_dot_split P (rotMean b) (shifted (rayMean P a) U Z)]
  change _ ≤ ‖frame (rotMean b * Pᗮ.starProjection)‖^2 + _
  change _ ≤ 1^2 * ‖frame (rotMean b * Pᗮ.starProjection)‖^2 at t
  unfold rayScore rayMean at *
  linarith only [z,t]

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! The score changes little when the two twisted products agree only on the translated good columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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
end BGT.Gap.Power.Rotations.Shifted
end

/-! Every twisted product has a rounded representative with small error on the current projected mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

structure ArcOrbit (D : Finset (Rot E)) (t q j : ℕ) (P : Submodule ℝ E)
    (b c : Finset (Rot E)) : Prop where
  step : j < t^459650
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b 1
  net : ArcNet D t (orbitLength t q j) P c
  nonempty : 1 ∈ D → b.Nonempty

theorem ArcOrbit.round (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (v : ArcOrbit D t q j P b c) (u : U ∈ D^(2*q)) (sub : a ⊆ b) (ne : a.Nonempty) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ invPower t 200 ∧
        ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ invPower t 2169799 := by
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
end BGT.Gap.Power.Rotations.Shifted
end

/-! Use a phase-labelled mesh already in the opening window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

theorem opening_edge (e : ℕ) : 2*openIndex e ≤ max 2016 (2*((e-2541500)/3)+30) := by
  unfold openIndex
  omega

theorem opening_mesh_fit (lo : 2170995 ≤ e) :
    (Rotations.Shifted.splitAt e+25)+(openIndex e+2)+(openIndex e+2) < e := by
  unfold Rotations.Shifted.splitAt openIndex
  split <;> omega

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Successive preliminary intervals with enough word length between them to test and rebalance a relative word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t q j : ℕ}

def nextOpening (t n : ℕ) := n+2*t^456501

theorem middle_room {n : ℕ} (big : 6000001 ≤ t) (q : ℕ) (step : j < n+t^456501) :
    6*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^456501 := Nat.pow_le_pow_right (by omega) (by decide)
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem first_short {n : ℕ} (q : ℕ) (step : j < n+t^456501)
    (fit : n+t^456501 ≤ t^456502) :
    6*orbitLength t q j ≤ 2*orbitLength t q (t^456502) := by
  have r := length_mono t q (show j+1 ≤ t^456502 by omega)
  rw [orbit_succ] at r
  omega

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Test the terminal mesh itself. Either it yields a better opening or its tensor screen pays the telescope. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.Shifted.Sketch.Spectrum

theorem terminal_trace_budget (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (T : Finset (Rot E)) (safe : SafeFamily t D J T id)
    (thin : ThinFamily T id J)
    (hlo : 3 ≤ k) (hhi : k ≤ 2110000) (fit : 2+(k+455363+19) ≤ j)
    (cap : j+5 ≤ 459360+k) (lim : j ≤ min (e+1) 3000001) (top : i+2 ≤ 414516)
    (ang : min (e+1) 3000001 < j+(i+i))
    (bad : ∀ x ∈ T, ∀ y ∈ T, invPower t (i+2) ≤ |tau (op (x⁻¹*y))| → ¬ RawOpening t J (x⁻¹*y)) :
    T.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 3000001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^455461 from Nat.pow_le_pow_right (by omega) (by decide))
    hlo hhi
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 459360)
    (by decide : 459360 < 459361)
  have deg := degree_price big (show openingPowers t ≤ t^455363 from le_rfl) (finrank ℝ E) k
  have decay : (tower t 459360)⁻¹^(finrank ℝ E*t^k) ≤
      invPower t (i+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at (a := k) big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T id safe thin (fun x => point x)
    (fun x _ => point_unit _) scale.max size
    fit lim (min_le_right _ _) ang
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op (x⁻¹*y))| ≤ invPower t (i+2)
  · exact Or.inl low
  have large : openingTrace t ≤ |tau (op (x⁻¹*y))| :=
    (invPower_mono big top).trans (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (safe x hx y hy) big b large).resolve_left
    (bad x hx y hy (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! A large terminal mesh permits a shorter trace exponent directly, before the Ramsey step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

theorem terminal_room (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n+t^456501) :
    2*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^456501 := Nat.pow_le_pow_right (by omega) (by decide)
  have a₀ : 0 < t^456501 := pow_pos (by omega) _
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem Ready.retry (p : Ready big i h S R J K)
    (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^456502)
    (x : U ∈ (relatives S R)^orbitLength t q (n+t^456501))
    (y : V ∈ (relatives S R)^orbitLength t q (n+t^456501))
    (lo : openIndex e+2 < v) (hi : v ≤ 414516)
    (trace : invPower t (v-3+2) ≤ |tau (op (U⁻¹*V))|)
    (raw : RawOpening t J (U⁻¹*V)) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W := by
  let := Ready.nontrivial p
  have mem : U⁻¹*V ∈ (relatives S R)^(2*orbitLength t q (n+t^456501)) := by
    rw [two_mul,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) x) y
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) mem
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (terminal_room big q le_rfl)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ v-3+2) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,by omega,g⟩

theorem terminal_trace_parameters {e v : ℕ} (low : 1003 ≤ v) (hi : v ≤ 414516)
    (top : e ≤ 3000001) (sharp : 2*v+2170999 ≤ e+34) (small : e ≤ 2562000+2*v) :
    let j := e-2*v+40
    let k := j+2000-459000
    3 ≤ k ∧ k ≤ 2110000 ∧ 2+(k+455363+19) ≤ j ∧ j+5 ≤ 459360+k ∧
    j ≤ min (e+1) 3000001 ∧ v-3+2 ≤ 414516 ∧ min (e+1) 3000001 < j+(v-3+(v-3)) := by
  dsimp only
  omega

theorem Ready.terminal_screen (p : Ready big i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^456502)
    (lo : openIndex e+2 < v) (hi : v ≤ 414516) (sharp : 2*v+2170999 ≤ e+34)
    (small : e ≤ 2562000+2*v)
    (bad : ¬ ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W)
    (mesh : Mesh J ((relatives S R)^orbitLength t q (n+t^456501)) a) :
    a.card ≤ 2^(finrank ℝ E*t^(e-2*v+40+4)) := by
  let := Ready.nontrivial p
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have idx := openIndex_range e
  have top := scale.hi
  have jle : n+t^456501 ≤ t^456502 := by unfold nextOpening at fit; omega
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun _ x _ y => Ready.safe_orbit p jle (mesh.subset x) (mesh.subset y)
  have thin : ThinFamily a id J := by
    intro U x V y ne
    exact none.small ((safe U x V y).mem (by unfold openingPowers; exact pow_pos (by omega) _)
      (arcLength_pos t)) (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (mesh.low U x V y ne)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := terminal_trace_parameters (by omega : 1003 ≤ v) hi top sharp small
  refine terminal_trace_budget (j:=e-2*v+40) (i:=v-3) (k:=e-2*v+40+2000-459000)
    big g p.units none a safe thin h₁ h₂ h₃ h₄ h₅ h₆ h₇ ?_
  intro U x V y trace raw
  exact bad (Ready.retry p g none fit (mesh.subset x) (mesh.subset y) lo hi trace raw)

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Run one preliminary interval with a chosen mean exponent and length offset. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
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

def windowPrice (χ v : ℕ) := χ+2170599-2*v

theorem Design.preliminary {χ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (w : W ∈ (relatives S R)^orbitLength t q n)
    (lo : openIndex e+2 ≤ v) (sharp : 2*v+2170999 ≤ e+34) (start : OpeningWord t v J W)
    (fit : n+t^456501 ≤ t^456502)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 423500 ≤ χ) (capχ : χ ≤ v)
    (fee : ∀ a : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (n+t^456501)) a →
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v-1)*t^456501)) :
    ∃ j < n+t^456501, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      (∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50) ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(windowPrice χ v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  have top := start.hi
  have room := fit.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 456502 ≤ 459650))
  have span : gapSpan t q (n+t^456501) ≤ openingSpan t q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (length_mono _ _ fit))
  obtain ⟨j,zj,step,a,c,g,f,hi⟩ := d.telescope_mesh p scale
    (by unfold windowPrice; omega) n fee
    (Early.subset none (pow_subset_pow_right (Ready.has_one p) span))
  have l := step.trans_le fit
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z : W ∈ (relatives S R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) (length_mono t q zj) w
  have y : a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v))*b.card := by
    obtain ⟨fund,par⟩ := early_payment (pilot_scale p.scale) big scale p.dim lo top sharp floor enough capχ
    have edge := opening_edge e
    exact Ready.high_gap p fund par (window_edge scale (by omega) edge)
      l.le none z (balanced_allowance (by omega : 3 ≤ t) start.squares) g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,step,b,c,⟨step.trans_le room,?_,n.apart,f,fun _ => ne⟩,n.low,?_,?_⟩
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
end BGT.Gap.Power.Rotations.Shifted
end
