/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EvaluationWeights
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotCheapScreen
public import PowerGap.IntervalPilotCircleKernel
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.IntervalPilotLocalRigidity
public import PowerGap.IntervalPilotRealPhase
public import PowerGap.IntervalPilotTraceCost
public import PowerGap.IntervalPilotWeightedDerivative
public import PowerGap.PilotPrelude
public import PowerGap.PulseMatrix

/-! A right singular subspace controls all almost fixed vectors, without a normality assumption or a loss of a logarithmic factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

theorem contraction_lower {Z : F →L[ℝ] F} (b : ‖Z‖ ≤ 1/2) (x : F) :
    ‖x‖ ≤ 2*‖(1-Z) x‖ := by
  have u := (Z.le_opNorm x).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have v := norm_sub_norm_le x (Z x)
  change ‖x‖ ≤ 2*‖x-Z x‖
  linarith only [u,v]

variable [FiniteDimensional ℝ F] {X : F →L[ℝ] F} {P : Submodule ℝ F}

theorem contraction_equiv {Z : F →L[ℝ] F} (b : ‖Z‖ ≤ 1/2) :
    ∃ g : F ≃ₗ[ℝ] F, ∀ x, g x = (1-Z) x := by
  let f := (1-Z).toLinearMap
  have inj : Function.Injective f := by
    intro u v e
    have eq : (1-Z) (u-v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr e
    have low := contraction_lower b (u-v)
    rw [eq,norm_zero,mul_zero] at low
    exact sub_eq_zero.mp (norm_le_zero_iff.mp low)
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,fun _ => rfl⟩

theorem fixed_space (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ finrank ℝ P ∧
      ∀ z : F, ∃ y ∈ Q, ‖z-y‖ ≤ 2*‖X z-z‖ := by
  obtain ⟨g,eq⟩ := contraction_equiv cut
  let h := g.symm.toLinearMap.comp X.toLinearMap
  refine ⟨P.map h,finrank_map_le _ _,?_⟩
  intro z
  refine ⟨h (P.starProjection z),⟨P.starProjection z,(P.orthogonalProjectionOnto z).property,rfl⟩,?_⟩
  apply (contraction_lower cut _).trans
  rw [← eq,map_sub,show g (h (P.starProjection z)) = X (P.starProjection z) from
    g.apply_symm_apply _,eq]
  change 2*‖z - X (Pᗮ.starProjection z) - X (P.starProjection z)‖ ≤ _
  rw [← sub_add_eq_sub_sub,add_comm (X _) (X _),← map_add,starProjection_add_starProjection_orthogonal,norm_sub_rev]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Approximate a family of unit vectors in a common space of smaller rank, and estimate the change of inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

theorem unit_in_space {Q : Submodule ℝ F} (u : ‖x‖ = 1)
    (close : ‖x-y‖ ≤ ε) (tiny : ε < 1) (hy : y ∈ Q) :
    ∃ v : Q, ‖v‖ = 1 ∧ ‖x-(v:F)‖ ≤ 2*ε := by
  have yp : 0 < ‖y‖ := by
    have a := norm_sub_norm_le x y
    linarith only [a,close,tiny,u]
  let v := ‖y‖⁻¹ • y
  have v1 : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr yp),
      inv_mul_cancel₀ yp.ne']
  refine ⟨⟨v,Q.smul_mem _ hy⟩,v1,?_⟩
  have err : ‖y-v‖ ≤ ε := by
    have yv : ‖y‖ • v = y := smul_inv_smul₀ yp.ne' y
    have e : y-v = (‖y‖-1) • v := by rw [sub_smul,one_smul,yv]
    rw [e,norm_smul,Real.norm_eq_abs,v1,mul_one,← u]
    exact (abs_norm_sub_norm_le y x).trans ((norm_sub_rev _ _).le.trans close)
  change ‖x-v‖ ≤ 2*ε
  exact (norm_sub_le_norm_sub_add_norm_sub x y v).trans
    ((add_le_add close err).trans_eq (two_mul _).symm)

theorem inner_nearby (xx : ‖x‖ = 1) (ww : ‖w‖ = 1)
    (a : ‖x-z‖ ≤ ε) (b : ‖y-w‖ ≤ ε) :
    |⟪z,w⟫| ≤ |⟪x,y⟫|+2*ε := by
  have u := abs_real_inner_le_norm (x-z) w
  rw [inner_sub_left,ww,mul_one] at u
  have v := abs_real_inner_le_norm x (y-w)
  rw [inner_sub_right,xx,one_mul] at v
  rw [abs_le] at u v
  apply abs_le.mpr
  constructor <;> linarith only [a,b,u.1,u.2,v.1,v.2,le_abs_self ⟪x,y⟫,neg_le_abs ⟪x,y⟫]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A low-dimensional almost-isometric image is obtained for all the chosen vectors simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

variable [FiniteDimensional ℝ F]
  {I : Type} {S : Finset I} {v : I → F} {X : F →L[ℝ] F} {P : Submodule ℝ F}

theorem fixed_images (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (unit : ∀ i ∈ S, ‖v i‖ = 1) (tiny : 2*ε < 1)
    (moved : ∀ i ∈ S, ‖X (v i) - v i‖ ≤ ε) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ finrank ℝ P ∧
      ∃ f : I → Q, (∀ i ∈ S, ‖f i‖ = 1) ∧
        ∀ i ∈ S, ∀ j ∈ S, |⟪f i,f j⟫| ≤ |⟪v i,v j⟫|+8*ε := by
  classical
  obtain ⟨Q,r,h⟩ := fixed_space cut
  have a (i : I) (hi : i ∈ S) : ∃ z : Q, ‖z‖ = 1 ∧ ‖v i-(z:F)‖ ≤ 2*(2*ε) := by
    obtain ⟨y,hy,close⟩ := h (v i)
    exact unit_in_space (unit i hi)
      (close.trans (mul_le_mul_of_nonneg_left (moved i hi) (by norm_num))) tiny hy
  choose! f b c using a
  refine ⟨Q,r,f,b,?_⟩
  intro i hi j hj
  change |⟪(f i:F),(f j:F)⟫| ≤ _
  exact (inner_nearby (unit i hi) (show ‖(f j:F)‖ = 1 from b j hj) (c i hi) (c j hj)).trans_eq
    (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The square filter bounds a thin family near an almost fixed subspace. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 1500000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct Submodule

theorem SafeFamily.fixed_count {b₀ : ℕ} (_vl : openIndex e + 2 ≤ b₀) (vh : b₀ ≤ 6316) (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (thin : ThinFamily S R J)
    {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {P : Submodule ℝ (E ⊗[ℝ] E)}
    (cut : ‖Y*Pᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ P ≤ finrank ℝ E*t^(openDim e+317-2*b₀))
    (moved : ∀ i ∈ S, ‖Y (point (R i))-point (R i)‖ ≤ invPower t (openIndex e+2)) :
    S.card ≤ 2^(finrank ℝ E*t^((openPrice e b₀-10)+4)) := by
  obtain ⟨Q,r,v,unit,h⟩ := fixed_images (v := fun i => point (R i)) cut
    (fun _ _ => point_unit _) (gap_tiny big (openIndex e)) moved
  have r₁ := openIndex_range e
  have r₂ : 289549 ≤ openDim e ∧ openDim e ≤ 300001 := by unfold openDim; omega
  have r₃ : openDim e+849-287399 ≤ 3*openIndex e+2 := by unfold openIndex; omega
  generalize hj : openPrice e b₀-10 = j₀
  unfold openPrice at hj
  refine p.cheap_count (i := openIndex e) big scale s b thin (by omega)
    (by omega) (by omega) (by omega)
    (r.trans (rank.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega : 0 < t) (le_max_right j₀ (openDim e+317-2*b₀))))))
    (le_max_left j₀ _) (by omega) (by omega) v unit ?_
  intro x hx y hy
  have w := h x hx y hy
  rw [point,point,frame_pair] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Estimates on a subspace of bounded codimension for rotations and their products. -/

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
variable {r q : ℕ} {ε δ η : ℝ} {P Q : Submodule ℝ E} {u v : ℂ}

def NearOn (V : Rot E) (A : E →L[ℝ] E) (r : ℕ) (ε : ℝ) :=
  ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧
    ∀ x ∈ Pᗮ, ‖V x-A x‖ ≤ ε*‖x‖

theorem NearOn.mult (a : NearOn U 1 r ε) (b : NearOn V 1 q δ) :
    NearOn (U*V) 1 (r+q) (ε+δ) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  change ‖U (V x) - x‖ ≤ _
  rw [add_mul,add_comm (ε*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ l)
  rw [← map_sub,U.norm_map]
  exact g

theorem scalar_norm_on_unit (s : ScalarList J K) (u : ℂ) (n : ‖x‖ = 1) :
    ‖scaleMatrix J u - 1‖ ≤ ‖scaleMatrix J u x - x‖ := by
  have h : scaleMatrix J u - 1 = scaleMatrix J (u-1) := by
    simp [scaleMatrix,sub_smul]
    abel
  change ‖scaleMatrix J u - 1‖ ≤ ‖(scaleMatrix J u - 1) x‖
  rw [h]
  rcases (scalar_cases s).1 with a|a
  · rw [a,scaleMatrix,smul_zero,add_zero,norm_smul,smul_apply,norm_smul,
      one_apply_eq_self,n,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [map_one] using norm_op (1 : Rot E))
  refine (scale_bound (Or.inr a) _).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq (x := scaleMatrix J (u-1) x),
    ← adjoint_inner_left,← mul_apply_eq_comp,scale_gram a,smul_apply,
    one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq,n,one_pow,mul_one]

theorem NearOn.realign (a : NearOn U 1 q δ) (b : NearOn U (scaleMatrix J u) r η)
    (s : ScalarList J K) (dim : q+r < finrank ℝ E) :
    NearOn U 1 r (δ+2*η) := by
  obtain ⟨Q,w,p⟩ := a
  obtain ⟨P,z,f⟩ := b
  obtain ⟨x,h,n⟩ := perp_unit ((add_rank_bound Q P).trans_lt ((Nat.add_le_add w z).trans_lt dim))
  have k := p x (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) h)
  have t := f x (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) h)
  have u₀ : ‖scaleMatrix J u - 1‖ ≤ η+δ := by
    refine (scalar_norm_on_unit s u n).trans ?_
    rw [n,mul_one] at k t
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans ?_
    rw [norm_sub_rev _ (U x)]
    exact add_le_add t k
  refine ⟨P,z,?_⟩
  intro y hy
  have i := ((scaleMatrix J u-1).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right u₀ (norm_nonneg _))
  rw [sub_apply] at i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u y) _).trans
    ((add_le_add (f y hy) i).trans_eq (by ring))

theorem NearOn.translate (a : NearOn U (scaleMatrix J u) r η)
    (b : NearOn V (scaleMatrix J v) r η) (s : ScalarList J K)
    (close : ‖u-v‖ ≤ η) : NearOn (U⁻¹*V) 1 (r+r) (3*η) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  have i := ((scaleMatrix J u - scaleMatrix J v).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((scale_difference (scalar_cases s).1 _ _).trans close) (norm_nonneg _))
  rw [sub_apply] at i
  change ‖U.symm (V x) - x‖ ≤ _
  rw [← U.norm_map (_ - _),map_sub,U.apply_symm_apply,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u x) _).trans ?_
  have e := norm_sub_le_norm_sub_add_norm_sub (scaleMatrix J u x) (scaleMatrix J v x) (V x)
  rw [norm_sub_rev (scaleMatrix J v x) (V x)] at e
  exact (add_le_add l (e.trans (add_le_add i g))).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! All the first-order remainders together and the final separation tolerance cost at most the allowed fraction of a displacement. -/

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

variable {t i j h q k e : ℕ} {r x y d : ℝ}

theorem tower_fraction (big : 6000001 ≤ t) {a b c : ℕ} (ha : a < c) (hb : b < c)
    (u : x ≤ tower t a) :
    x * (tower t c)⁻¹ ≤ (tower t b)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans (radix_product big ha hb)

theorem digit_room (big : 6000001 ≤ t) (v : e ≤ 300001)
    (lo : (tower t 20460)⁻¹ ≤ x) (hi : x ≤ (tower t ((587400-2*e)+27))⁻¹) :
    (tower t 20710)⁻¹ + 2*((digitRank t e*digitBase t e:ℕ)*x)^2 ≤ (tower t 5)⁻¹*x := by
  have a : 2 * (tower t 20710)⁻¹ ≤ (tower t 5)⁻¹*x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr (tower_pos t 5).le))
    rw [← div_eq_mul_inv,← mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _)
      (mul_pos (tower_pos _ _) (tower_pos _ _)),one_mul]
    exact (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 20461 (by decide)))
      (radix_product big (by decide : 5 < 20461) (by decide))
      (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))
  have ax : 4 * (↑(digitRank t e*digitBase t e):ℝ)^2 ≤ tower t ((587400-2*e)+25) :=
    (mul_le_mul ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big ((587400-2*e)+23) (by omega)))
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (digit_count big v) 2).trans
        (tower_raise big (by omega : ((587400-2*e)+22) < ((587400-2*e)+23)) (by omega)))
      (sq_nonneg _) (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))
  have p := ((inv_pos.mpr (tower_pos _ _)).trans_le lo).le
  have b : (4*(↑(digitRank t e*digitBase t e):ℝ)^2)*x ≤ (tower t 5)⁻¹ :=
    (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (tower_fraction big (by omega) (by omega) ax)
  linarith only [a,mul_le_mul_of_nonneg_right b p]

theorem dimension_small (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 300001) :
    4*d ≤ tower t 4 ∧ 2*√d ≤ tower t 4 := by
  have q : 4*power t 300001 ≤ tower t 4 := by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 300001 4 (by decide) (by decide)
  have z : √d ≤ power t 300001 := by
    exact (sqrt_le_iff.mpr ⟨(power_pos big _).le,
      dim.trans (le_self_pow₀ (power_one big _) (by decide))⟩)
  constructor <;> linarith only [p,dim,q,z]

theorem digit_relative (big : 6000001 ≤ t) (_v : e ≤ 300001) (p : 0 ≤ d) (dim : d ≤ power t 300001) :
    4*d*(tower t 4)⁻¹ ≤ 1 ∧
    √d*(2*(tower t 5)⁻¹) ≤ (tower t 4)⁻¹ ∧
    √d*(tower t ((587400-2*e)+30))⁻¹ ≤ (tower t 4)⁻¹ ∧
    √d*(2*(tower t ((587400-2*e)+30))⁻¹) ≤ (tower t ((587400-2*e)+27))⁻¹ := by
  obtain ⟨a,b⟩ := dimension_small big p dim
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul,
    ← mul_assoc (√d) 2,← mul_assoc (√d) 2,mul_comm (√d) 2]
  refine ⟨a,tower_fraction big (by decide) (by decide) b,?_,
    tower_fraction big (by omega) (by omega) b⟩
  exact tower_fraction big (by omega : 4 < ((587400-2*e)+30)) (by omega) (by linarith [sqrt_nonneg d])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Polynomial factors absorbed by the lower scale in the commutator argument. -/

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


theorem tower_up (big : 6000001 ≤ t) (a : ℕ) (v : 2 ≤ a) (h : x ≤ 80000) :
    x ≤ tower t a := h.trans (tower_big big a v)

theorem tower_times (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (y₀ : y ≤ tower t b) (u : a < c) (v : b < c) (z : 0 ≤ y) :
    x*y ≤ tower t c :=
  (mul_le_mul x₀ y₀ z (tower_pos _ _).le).trans (radix_product big u v)

theorem tower_steps (big : 6000001 ≤ t) {a c : ℕ} (h : x ≤ tower t a)
    (u : a < c) (n : k ≤ t) (z : 0 ≤ x) : x^k ≤ tower t c :=
  (pow_le_pow_left₀ z h _).trans (tower_raise big u n)

theorem pulse_fourth (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    16*(d:ℝ)^2 < (tower t 12)^5 := by
  have a : 32*(d:ℝ)^2 ≤ tower t 12 :=
    tower_times big (tower_up big 3 (by decide) (by norm_num))
      (tower_steps big (projected_dim big dim 3 (by decide)) (by decide : 3 < 4)
        (by omega) (by positivity)) (by decide) (by decide) (by positivity)
  refine lt_of_lt_of_le ?_ (le_self_pow₀ (tower_one t 12) (by decide : 5 ≠ 0))
  linarith only [a,tower_pos t 12]

theorem pulse_large (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (tower t 12)^2 := by
  have h := projected_dim big dim 3 (by decide)
  have a : (d:ℝ)^2+1 ≤ tower t 5 := by
    have x := tower_steps big h (by decide : 3 < 4) (by omega : 2 ≤ t) (by positivity)
    have y : 2*tower t 4 ≤ tower t 5 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 4]
  have c : 52*((d:ℝ)^2+1)^4+2 ≤ tower t 7 := by
    have x := tower_steps big a (by decide : 5 < 6) (by omega : 4 ≤ t) (by positivity)
    have y : 54*tower t 6 ≤ tower t 7 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 6]
  refine (tower_times big h c (by decide : 3 < 12) (by decide) (by positivity)).trans_lt ?_
  nlinarith only [tower_big big 12 (by decide)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! There is room at both ends of the interval of displacements. -/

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


theorem tower_margin (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (u : a < c) (v : b+1 < c) (q : k ≤ t) :
    x * (tower t c)⁻¹ ≤ ((tower t b)⁻¹)^k := by
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact tower_times big x₀ (tower_raise big (by omega : b < b+1) q) u v
    (pow_nonneg (tower_pos _ _).le _)

theorem pulse_digits (big : 6000001 ≤ t) (a : 287395 ≤ e) (v : e ≤ 300001) :
    (4*((digitRank t e * digitBase t e:ℕ):ℝ)^2)^2 * (tower t 12802)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  have u := tower_steps big (digit_count big v) (by omega : (587400-2*e)+22 < 12792)
    (by omega : 2 ≤ t) (Nat.cast_nonneg _)
  have y := tower_times big (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000)) u
    (by decide : 3 < 12793) (by decide) (sq_nonneg _)
  exact tower_steps big y (by decide) (by omega) (by positivity)

theorem pulse_parameters (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    2*(tower t 20710)⁻¹ ≤ ((tower t 20460)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower t 20610)⁻¹ ≤ ((tower t 20460)⁻¹)^6 ∧
    (d:ℝ)^8*(tower t 20610)⁻¹ ≤ ((tower t 20460)⁻¹)^3 := by
  have g := projected_dim big dim 3 (by decide)
  have u := tower_times big (tower_up big 3 (by decide) (by norm_num : (8:ℝ) ≤ 80000))
    (tower_steps big g (by decide : 3 < 4) (by omega : 6 ≤ t) (by positivity))
    (by decide : 3 < 5) (by decide) (by positivity)
  exact ⟨tower_margin big (tower_up big 3 (by decide) (by norm_num)) (by decide)
      (by decide) (by omega),tower_margin big u (by decide) (by decide) (by omega),
    tower_margin big (tower_steps big g (by decide : 3 < 4) (by omega) (by positivity))
      (by decide) (by decide) (by omega)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Select a pair imposing line orthogonality also after applying the second rotation. -/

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
variable {P Q : Submodule ℝ E}

theorem triple_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (d : 12*finrank ℝ P < finrank ℝ E) :
    ∃ p : E, ‖p‖ = 1 ∧ fieldLine J K p ≤ Pᗮ ∧
      fieldLine J K (R p) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ := by
  let F := forbidden J K P
  let G (V : Rot E) := F.map (adjoint (op V)).toLinearMap
  let H := F ⊔ (G R ⊔ G S)
  have r : finrank ℝ F ≤ 4*finrank ℝ P := forbidden_rank _ _ _
  have g (V : Rot E) : finrank ℝ (G V) ≤ finrank ℝ F := finrank_map_le _ _
  have a : finrank ℝ H < finrank ℝ E := by
    have c := add_rank_bound F (G R ⊔ G S)
    have e := add_rank_bound (G R) (G S)
    have m := g R
    have n := g S
    unfold H
    omega
  obtain ⟨p,f,u⟩ := perp_unit a
  have h (V : Rot E) (v : G V ≤ H) : V p ∈ Fᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have i : adjoint (op V) y ∈ G V := ⟨y,hy,rfl⟩
    have l := (mem_orthogonal _ _).mp f _ (v i)
    rw [adjoint_inner_left] at l
    exact l
  exact ⟨p,u,field_free s (orthogonal_le (show F ≤ H from le_sup_left) f),
    field_free s (h R (le_trans le_sup_left le_sup_right)),
    field_free s (h S (le_trans le_sup_right le_sup_right))⟩

theorem pair_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (i : Q ≤ P) (d : 12*(finrank ℝ P + 8) < finrank ℝ E) :
    ∃ p w : E, LinePair J K Q p w ∧ fieldLine J K (R p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ (fieldLine J K (S p))ᗮ := by
  obtain ⟨p,u,a,b,c⟩ := triple_perp s R S P (by omega)
  let A := fieldLine J K p
  let B := fieldLine J K (S p)
  let T := P ⊔ (A ⊔ B)
  have h : 12*finrank ℝ T < finrank ℝ E := by
    have j : finrank ℝ A ≤ 4 := line_rank_le _ _ _
    have k : finrank ℝ B ≤ 4 := line_rank_le _ _ _
    have l := add_rank_bound A B
    have m := add_rank_bound P (A ⊔ B)
    unfold T
    omega
  obtain ⟨w,v,e,_,f⟩ := triple_perp s R S T h
  have j := orthogonal_le (show P ≤ T from le_sup_left)
  have k := orthogonal_le (show A ≤ T from le_trans le_sup_left le_sup_right)
  have l := orthogonal_le (show B ≤ T from le_trans le_sup_right le_sup_right)
  exact ⟨p,w,⟨u,v,a.trans (orthogonal_le i),e.trans (j.trans (orthogonal_le i)),
    perp_symmetry (e.trans k)⟩,b,f.trans j,c,f.trans l⟩

def lineGuard (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :=
  (Q ⊔ L) ⊔ (L.map M.toLinearMap ⊔ L.map (adjoint M).toLinearMap)

theorem guard_rank (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :
    finrank ℝ (lineGuard Q L M) ≤ finrank ℝ Q + 3*finrank ℝ L := by
  refine (add_rank_bound _ _).trans ?_
  refine (Nat.add_le_add (add_rank_bound _ _) (add_rank_bound _ _)).trans ?_
  refine (Nat.add_le_add le_rfl
    (Nat.add_le_add (finrank_map_le _ _) (finrank_map_le _ _))).trans ?_
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A lower bound on a mixed entry obtained by two independent rotations. -/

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

open TensorProduct

variable {a c : E} {h : ℝ} {μ : Law E}

theorem drawn_gram (μ : Law E) (a : E) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*twoDraw μ
      (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
  let v (R : Rot E) := R.symm a ⊗ₜ[ℝ] R.symm a
  let T := μ.mean v
  let O := vec (1 : E →L[ℝ] E)
  have d : ⟪T,O⟫ = ‖a‖^2 := by
    rw [show T = μ.mean v from rfl, Law.mean_inner]
    have e (R : Rot E) : ⟪v R,O⟫ = ‖a‖^2 := by
      refine (real_inner_comm O (v R)).trans ?_
      unfold v O
      rw [← mat_inner,mat_vec,one_apply_eq_self,
        real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
    simp_rw [e]
    exact μ.mean_const _
  have g : ‖T‖^2 = twoDraw μ (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold T twoDraw
    rw [Law.mean_inner]
    have e (R : Rot E) : ⟪v R,μ.mean v⟫ =
        μ.mean (fun S => ⟪R.symm a,S.symm a⟫^2) := by
      refine (real_inner_comm (μ.mean v) (v R)).trans ?_
      rw [Law.mean_inner]
      unfold v
      simp only [inner_tmul,real_inner_comm _ (R.symm a),sq]
    simp_rw [e]
  have w := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) T O) 2
  rw [Real.norm_eq_abs,sq_abs,d,mul_pow _ _ 2,g,show ‖O‖^2 = (finrank ℝ E:ℝ) from vec_id_sq,mul_comm] at w
  rwa [← pow_mul] at w

omit [FiniteDimensional ℝ E] in
theorem two_draw_le (μ : Law E) {f g : Rot E → Rot E → ℝ}
    (h : ∀ R ∈ μ.atoms, ∀ S ∈ μ.atoms, f R.2 S.2 ≤ g R.2 S.2) :
    twoDraw μ f ≤ twoDraw μ g := by
  simp only [twoDraw,Law.mean,smul_eq_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (μ.pos j hj)) (μ.pos i hi)

theorem gram_cross (μ : Law E) (na : ‖a‖ ≤ h) (cl : ‖a+c‖ ≤ h^2) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*(2*twoDraw μ (fun R S => ⟪R.symm a,S.symm c⟫^2)+2*h^6) := by
  have hp := (norm_nonneg a).trans na
  refine (drawn_gram μ a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let f (R S : Rot E) := 2*⟪R.symm a,S.symm c⟫^2+2*h^6
  have b (R S : Rot E) : ⟪R.symm a,S.symm a⟫^2 ≤ f R S := by
    have t := norm_inner_le_norm (𝕜 := ℝ) (R.symm a) (S.symm (a+c))
    rw [Real.norm_eq_abs, R.symm.norm_map, S.symm.norm_map] at t
    have u := t.trans (mul_le_mul na cl (by positivity) hp)
    rw [map_add,inner_add_right] at u
    have j := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at j
    unfold f
    nlinarith only [j,sq_nonneg (⟪R.symm a,S.symm a⟫+2*⟪R.symm a,S.symm c⟫)]
  refine (two_draw_le (g := f) μ (fun R _ S _ => b R.2 S.2)).trans_eq ?_
  have l (Z : Rot E → ℝ) :
      μ.mean (fun X => 2*Z X+2*h^6) = 2*μ.mean Z + 2*h^6 := by
    rw [Law.mean_add,Law.mean_const]
    simp only [Law.mean,smul_eq_mul,mul_sum,mul_left_comm (2:ℝ)]
  unfold f twoDraw
  simp_rw [l]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Transport a degree-four test separately in its two independent rotations. -/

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

variable {Q : Submodule ℝ E} {μ : Law E} {t m : ℕ} {C : ℝ}

theorem back_chain (U V : Rot E) (M : E →L[ℝ] E) :
    back (U*V) M = back V (back U M) := by
  simp only [back,reverse_adj]
  simp only [mul_inv_rev,map_mul,mul_assoc]

theorem test_back (a : ‖A‖ ≤ 1) :
    MatrixTest 2 ((dR E)^2) (fun U => back U A) := by
  have t := ((test_op.adj.mul (MatrixTest.fixed a)).mul test_op)
  exact t.weaken (by decide) (by ring_nf; exact le_rfl)

theorem test_delta {F G : Rot E → E →L[ℝ] E} {C D : ℝ}
    {m n : ℕ} (f : MatrixTest m C F) (g : MatrixTest n D G)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    PolyTest ((m+n)+(m+n)) (4*(dR E * (C*D))^2)
      (fun R => ⟪lieDelta (F R) (G R) x,z⟫^2) := by
  have d := (f.mul g x z p q).sub ((g.mul f x z p q).weaken (le_of_eq (Nat.add_comm n m))
    (show dR E * (D*C) ≤ dR E * (C*D) by rw [mul_comm D C]))
  simp only [lieDelta,sub_apply,inner_sub_left,sq]
  exact (d.mul d).weaken le_rfl (by ring_nf; exact le_rfl)

theorem test_bracket_first (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (S : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun R => (bracketEntry A B x z R S)^2) :=
  (test_delta (test_back a) (MatrixTest.fixed ((back_bound B S).trans b)) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

theorem test_bracket_second (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (R : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun S => (bracketEntry A B x z R S)^2) :=
  (test_delta (MatrixTest.fixed ((back_bound A R).trans a)) (test_back b) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

omit [FiniteDimensional ℝ E] in
theorem draws_comm (μ : Law E) (f : Rot E → Rot E → ℝ) :
    twoDraw μ f = twoDraw μ (fun R S => f S R) := by
  simp only [twoDraw,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [FiniteDimensional ℝ E] in
theorem shift_second (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (o : m ≤ momentOrder t (finrank ℝ E)) (f : Rot E → Rot E → ℝ)
    (poly : ∀ R, PolyTest m C (f R)) :
    twoDraw μ (fun R S => f R (U*S)) ≤ twoDraw μ f + C*(tower t 20610)⁻¹ := by
  have p (R : Rot E) : μ.mean (fun S => f R (U*S)) ≤ μ.mean (f R) + C*(tower t 20610)⁻¹ :=
    sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (l.poly u o (poly R)))
  unfold twoDraw
  refine le_trans ?_ ((μ.mean_add _ (fun _ => C*(tower t 20610)⁻¹)).trans
    (congrArg (_ + ·) (μ.mean_const _))).le
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p _) (μ.pos i hi)

theorem shift_bracket (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (v : Admissible Q J K V) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back U M) (back V M) x z R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M M x z R S)^2) + 8*(dR E)^6*(tower t 20610)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M M x z R S)^2
  have i := shift_second l v o (fun R S => f (U*R) S)
    (fun R => test_bracket_second a a p q (U*R))
  have j := shift_second l u o (fun S R => f R S) (test_bracket_first a a p q)
  have k : twoDraw μ (fun R S => f (U*R) (V*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 20610)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The difference of two conjugates isolates the part of a column outside one field line. -/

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
variable {P Q L : Submodule ℝ E} {y w : E}

def reflectGap (L : Submodule ℝ E) (M : E →L[ℝ] E) := M - back (negateOn L) M

theorem back_at (V : Rot E) (M : E →L[ℝ] E) (x : E) :
    back V M x = V⁻¹ (M (V x)) := by
  rw [back,reverse_adj]
  rfl

theorem adj_back (V : Rot E) (M : E →L[ℝ] E) :
    adjoint (back V M) = back V (adjoint M) := by
  rw [back,transpose_mul,transpose_mul,adjoint_adjoint,back,mul_assoc]

theorem adj_reflect (L : Submodule ℝ E) (M : E →L[ℝ] E) :
    adjoint (reflectGap L M) = reflectGap L (adjoint M) := by
  rw [reflectGap,map_sub,adj_back]
  rfl

theorem reflect_at (v : x ∈ L) (M : E →L[ℝ] E) :
    reflectGap L M x = (2:ℝ) • Lᗮ.starProjection (M x) := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_flip v,
    map_neg,map_neg,sub_neg_eq_add,negateOn,reflection_apply,two_smul,two_smul]
  abel

theorem reflect_zero (v : y ∈ Lᗮ) (h : M y ∈ Lᗮ) : reflectGap L M y = 0 := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_fix v,negateOn_fix h,sub_self]

theorem guard_orthogonal (a : x ∈ L) (b : P ≤ (lineGuard Q L M)ᗮ) :
    P ≤ Qᗮ ∧ P ≤ Lᗮ ∧ M x ∈ Pᗮ ∧ adjoint M x ∈ Pᗮ ∧
    ∀ y ∈ P, M y ∈ Lᗮ := by
  have c := perp_symmetry b
  have j : L.map M.toLinearMap ≤ Pᗮ := (le_trans le_sup_left le_sup_right).trans c
  have k : L.map (adjoint M).toLinearMap ≤ Pᗮ := (le_trans le_sup_right le_sup_right).trans c
  refine ⟨b.trans (orthogonal_le (le_trans le_sup_left le_sup_left)),
    b.trans (orthogonal_le (le_trans le_sup_right le_sup_left)),
    j ⟨x,a,rfl⟩,k ⟨x,a,rfl⟩,?_⟩
  intro y hy
  apply (mem_orthogonal _ _).mpr
  intro z hz
  rw [← adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp (k ⟨z,hz,rfl⟩) y hy

theorem projected_guard (a : P ≤ Lᗮ) (b : z ∈ Pᗮ) :
    Lᗮ.starProjection z ∈ Pᗮ := by
  rw [starProjection_orthogonal_val]
  exact sub_mem b (perp_symmetry a (L.starProjection_apply_mem _))

def lineSwap (J K : E →L[ℝ] E) (y x : E) := negateOn (fieldLine J K (y-x))

theorem swap_reflect (s : ScalarList J K) (e : ‖y‖ = ‖x‖)
    (p : fieldLine J K y ≤ (fieldLine J K x)ᗮ)
    (b : M x ∈ (fieldLine J K y)ᗮ) :
    back (lineSwap J K y x) (reflectGap (fieldLine J K x) M) y =
      (2:ℝ) • (fieldLine J K x)ᗮ.starProjection (M x) := by
  have c := projected_guard p b
  have d := (fieldLine J K x)ᗮ.starProjection_apply_mem (M x)
  have f := perp_symmetry (field_sub (perp_symmetry (field_orthogonal s c))
    (perp_symmetry (field_orthogonal s d)))
  rw [lineSwap,back_at,negateOn_inv,field_swap s e p,
    reflect_at (fieldLine_self _ _ _),map_smul,negateOn_fix (f (fieldLine_self _ _ _))]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A mixed correlation is a commutator entry for two reflected differences. -/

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
variable {Q L : Submodule ℝ E} {p w a c : E}

def offLine (J K M : E →L[ℝ] E) (x : E) :=
  (fieldLine J K x)ᗮ.starProjection (M x)

theorem bracket_at {p w : E}
    (b : B p = 0) (i : A p = (2:ℝ) • a) (j : adjoint B w = (2:ℝ) • c) :
    ⟪lieDelta A B p,w⟫ = -(4:ℝ) * ⟪a,c⟫ := by
  rw [lieDelta,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    b,map_zero,zero_sub,inner_neg_left,← adjoint_inner_right,i,j,
    real_inner_smul_right,real_inner_smul_left]
  ring

theorem swap_vanish (m : fieldLine J K x ≤ (fieldLine J K p)ᗮ)
    (a : fieldLine J K w ≤ (fieldLine J K p)ᗮ) (b : M p ∈ (fieldLine J K x)ᗮ) :
    back (lineSwap J K w x) (reflectGap (fieldLine J K x) M) p = 0 := by
  have i := perp_symmetry (field_sub a m) (fieldLine_self _ _ _)
  rw [back_at,lineSwap,negateOn_fix i,
    reflect_zero (perp_symmetry m (fieldLine_self _ _ _)) b,map_zero]

theorem bracket_mixed (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      bracketEntry (back g (reflectGap (fieldLine J K x) M))
        (back k (reflectGap (fieldLine J K x) M)) p w R S =
        -(4:ℝ) * ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫ := by
  let L := fieldLine J K x
  have h : 12*(finrank ℝ (lineGuard Q L M)+8) < finrank ℝ E := by
    have i := guard_rank Q L M
    have l : finrank ℝ L ≤ 4 := line_rank_le _ _ _
    omega
  obtain ⟨p,w,e,u,v,y,z⟩ := pair_perp s R S (lineGuard Q L M)
    (show Q ≤ _ from le_trans le_sup_left le_sup_left) h
  have m := fieldLine_self J K x
  obtain ⟨u₁,u₂,u₃,_,_⟩ := guard_orthogonal m u
  obtain ⟨v₁,v₂,_,v₄,_⟩ := guard_orthogonal m v
  obtain ⟨_,y₂,_,_,y₅⟩ := guard_orthogonal m y
  refine ⟨p,w,lineSwap J K (R p) x,lineSwap J K (S w) x,e,field_sign s (field_sub u₁ f),
    field_sign s (field_sub v₁ f),?_⟩
  unfold bracketEntry
  apply bracket_at
  · rw [back_at,swap_vanish (perp_symmetry y₂) z (y₅ _ (fieldLine_self _ _ _)),map_zero]
  · rw [back_at,swap_reflect s (by rw [R.norm_map,e.left,n]) u₂ u₃,map_smul]
    rfl
  · rw [adj_back,adj_back,adj_reflect,back_at,
      swap_reflect s (by rw [S.norm_map,e.right,n]) v₂ v₄,map_smul]
    rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
