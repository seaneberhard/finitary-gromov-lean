/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterBulkCycle
public import PowerGap.ShorterCircleDeficit
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterPulseCommutator
public import PowerGap.ShorterSummandTotal
public import PowerGap.ShorterSymmetricDegree

/-! A conjugacy orbit at high dimension, conditional on packing at smaller parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem commute_powers (left : ∀ j, ∀ V ∈ T^j, Commute J (op V)) (x y : ℕ) :
    ∀ U ∈ (T^x)^y, Commute J (op U) := by
  rw [← pow_mul]
  exact left _

set_option maxHeartbeats 1000000 in
theorem Parameters.count_on (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i))
    (sym : A₀⁻¹ = A₀) (u : 1 ∈ A₀^2) (v : (A₀^2)⁻¹ = A₀^2) (f : A₀^2 ⊆ D)
    (inside : (A₀^2)^(2^(t^563900)) ⊆ D) (h : A₀ ⊆ D) (w : 1 ∈ D) (x : D⁻¹ = D)
    (l : ∀ U ∈ D^4, Commute J (op U)) (bad : ¬ HigherStart t (i-3) J (D^4))
    (p : PlaneBounds J K D (D^4) (D^(2^(t^564280))) P (t^b) (tower t 564270)⁻¹
      (tower t 564200)⁻¹ (tower t 564240)⁻¹ 1 (tower t 564160)⁻¹
      (invPower (t^3000001) 5) (wordEps (t^563900)))
    (y : W ∈ A₀) (light : PairAllowance (t^K₁) W p₁)
    (mesh : Mesh J A₀ a₀) (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z₁))*b₀.card := by
  have c : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ D^4 :=
    fun _ m _ n => pow_subset_pow_right w (by decide) (diff x m n)
  have total := p.total (T := A₀^2) (L := D^4) s.budget big size fund u v f inside
    (one_mem_pow w) c l bad (h y) light mesh.apart
    (fun _ m _ n => diff sym (mesh.subset m) (mesh.subset n)) msh
    (fun _ m _ n => orbit w x (h y) (h (mesh.subset m)) (h (mesh.subset n)) (six s.big))
  rw [← mul_assoc,← pow_add] at total
  exact total.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) s.charge))

set_option maxHeartbeats 1000000 in
theorem Parameters.count (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (base : Rotations.Shorter.splitAt e+20 ≤ b)
    (span : Rotations.Shorter.splitAt e+2*i+220 ≤ e)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i))
    (one : 1 ∈ A₀) (sym : A₀⁻¹ = A₀) (left : ∀ j, ∀ V ∈ (A₀^2)^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i ((A₀^2)^horizon t) J)
    (y : W ∈ A₀) (light : PairAllowance (t^K₁) W p₁)
    (mesh : Mesh J A₀ a₀) (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z₁))*b₀.card := by
  have u : 1 ∈ A₀^2 := one_mem_pow one
  have v := symmetric_powers sym 2
  have f := inclusion u (show 0 < (2:ℕ)^(t^563900) from Nat.pow_pos (by decide))
  have h := (inclusion one (by decide : 0 < 2)).trans f
  exact Exists.elim (s.envelope base u v left sc z) (fun P p =>
    s.count_on (D := (A₀^2)^(2^(t^563900))) big size fund sym u v f
      (Subset.refl _) h (one_mem_pow u) (symmetric_powers v _) (commute_powers left _ 4)
      (no_start s.big span u s.start z) p y light mesh msh)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A right singular subspace controls all almost fixed vectors, without a normality assumption or a loss of a logarithmic factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Approximate a family of unit vectors in a common space of smaller rank, and estimate the change of inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A low-dimensional almost-isometric image is obtained for all the chosen vectors simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Relative power traces have precisely the required real polynomial row degree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {I : Type} {f : I → Rot E} {W : Submodule ℝ (I → ℝ)}

theorem power_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (x y : E) : (fun i => ⟪op ((f i)^n) x,y⟫) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero,map_one,one_apply_eq_self]
    simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using
      ((1 : Submodule ℝ (I → ℝ)).smul_mem ⟪x,y⟫
        (Submodule.one_le.mp (le_refl (1 : Submodule ℝ (I → ℝ)))))
  | succ n ih =>
    have eq : (fun i => ⟪op ((f i)^(n+1)) x,y⟫) =
        ∑ j, (fun i => ⟪op (f i) x,d j⟫) * (fun i => ⟪op ((f i)^n) (d j),y⟫) := by
      ext i
      rw [Finset.sum_apply,pow_succ,map_mul,mul_apply_eq_comp,← adjoint_inner_right,
        ← d.sum_inner_mul_inner]
      simp only [Pi.mul_apply,adjoint_inner_right]
    rw [eq,pow_succ']
    exact (W*W^n).sum_mem (fun j _ => Submodule.mul_mem_mul (rows x (d j)) (ih (d j) y))

theorem tau_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (X : E →L[ℝ] E) : (fun i => tau (X * op ((f i)^n))) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  have eq : (fun i => tau (X * op ((f i)^n))) =
      (dR E)⁻¹ • ∑ j, (fun i => ⟪op ((f i)^n) (d j),adjoint X (d j)⟫) := by
    ext i
    rw [tau_eq,realTr_basis d,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    simp only [mul_apply_eq_comp,adjoint_inner_right]
  rw [eq]
  exact (W^n).smul_mem _ ((W^n).sum_mem fun _ _ => power_row rows n _ _)

theorem trace_degree (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (J : E →L[ℝ] E) : Degree W n (fun i => rotTrace J ((f i)^n)) := by
  refine ⟨?_,tau_row rows n (adjoint J)⟩
  simpa only [one_mul,rotTrace,ctau] using tau_row rows n 1

theorem relative_powers (unit : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) {z : I → Labels E → ℂ} (v : ∀ i, Phases J (g⁻¹ * f i) (z i)) :
    PowerSums W z := by
  have e (x y : E) : (fun i => ⟪op (g⁻¹*f i) x,y⟫) ∈ W := by
    have w (i : I) : ⟪op (g⁻¹*f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
      rw [map_mul,← adjoint_inner_left,counit]
      rfl
    simp_rw [w]
    exact rows x (op g y)
  refine ⟨unit,fun i => (v i).unit,?_⟩
  intro n
  simp_rw [(v _).power n]
  exact (trace_degree (f := fun i => g⁻¹*f i) e n J).scale _

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! At the first exceptional power the earlier traces are small and every multiple remains close to a phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {D : Finset (Rot E)} {Q H r q : ℕ} {ε θ : ℝ} {w : Labels E → ℂ}

theorem Phases.norm (p : Phases J V w) (k : ℕ) :
    ‖∑ i, (w i)^k‖ = Fintype.card (Labels E) * bias J (V^k) := by
  rw [p.power,norm_mul,Complex.norm_natCast]
  rfl

theorem Phases.moments (p : Phases J V w)
    (low : ∀ j, 0 < j → j < r → bias J (V^j) ≤ 1/100)
    (flat : FlatPowers J (V^r) H ε) : Moments w H r ε := by
  refine ⟨p.unit,?_,?_⟩
  · intro j jp hj
    rw [p.norm]
    exact (mul_le_mul_of_nonneg_left (low j jp hj) (by positivity)).trans_eq (by ring)
  intro j hj
  simp_rw [← pow_mul]
  rw [p.norm,pow_mul]
  have g := mul_le_mul_of_nonneg_left (flat j hj.le)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Labels E)))
  rwa [mul_sub,mul_one] at g

theorem identity_phases [Nontrivial E] (s : ScalarList J K) :
    Phases J 1 (1 : Labels E → ℂ) := by
  refine ⟨by simp,?_⟩
  intro k
  simp [rotTrace,ctau_one (scalar_skew (scalar_cases s).1)]

theorem choose_phases [Nontrivial E] (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ w, Phases J V w ∧ (V = 1 → w = 1) := by
  by_cases e : V = 1
  · subst V; exact ⟨1,identity_phases s,fun _ => rfl⟩
  obtain ⟨v,p⟩ := phase_list s a
  exact ⟨v,p,fun h => (e h).elim⟩

theorem first_order [Nontrivial E] (s : ScalarList J K) (b : Early D J ε θ)
    (a : EarlyOrbit D J H Q V) (hp : 0 < H) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (p : Phases J V w) (start : bias J V ≤ 1/100)
    (high : ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)) :
    ∃ r, 2 ≤ r ∧ r ≤ Q ∧ Moments w H r ε := by
  let u := (Icc 1 Q).filter (fun j => 1/100 < bias J (V^j))
  have ne : u.Nonempty := by
    obtain ⟨j,hj,g⟩ := high
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := u.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ u from min'_mem u ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have n : r ≠ 1 := by
    intro e
    rw [e,pow_one] at h
    exact h.not_ge start
  refine ⟨r,by omega,rq,p.moments ?_ (b.flat s en tiny hp
    (fun j hj => a.lift rq j (by omega)) h)⟩
  intro j jp hj
  exact le_of_not_gt fun g => hj.not_ge (min'_le u j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The detector evaluated on relative products has controlled row degree and exponentially suppresses every short resonance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {H Q N m t : ℕ} {ε a θ : ℝ} {D : Finset (Rot E)}

structure Screen (B : Type) [Fintype B] (Q H N m t : ℕ) (ε a : ℝ) where
  f : Interpolator Q m H (weight N) (Fin (width t))
  p : Fin (8*N) → Fin (width t) → B
  good : TestsAt Q p
  i : Fin (width t)
  count : 0 < N
  low : 64*width t*ε^2 ≤ 1
  room : weight N * (m * (width t * (((128*Q:ℕ):ℝ)*(32/H)))) ≤ a
  pos : 0 ≤ a
  half : a ≤ 1/2
  long : 0 < H

variable [Nontrivial E] {I : Type} {W : Submodule ℝ (I → ℝ)}

def Resonance (J : E →L[ℝ] E) (Q : ℕ) (V : Rot E) : Prop :=
  ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)

theorem Screen.matrix (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (unit : (1 : I → ℝ) ∈ W) (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(orderDegree N t Q m)) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ 2) ∧
      (∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) → |T i j| ≤ a^N) := by
  have : Nonempty (Labels E) := by
    apply Fintype.card_pos_iff.mp
    rw [labels_card]
    exact Nat.mul_pos finrank_pos (by decide)
  choose z phase diag using fun i j => choose_phases s (safe i j).central
  refine ⟨fun i j => detector w.f w.p w.i (z i j),?_,?_,?_,?_⟩
  · intro i
    exact detector_degree _ _ _ (relative_powers unit rows (f i) (phase i))
  · intro i
    change detector w.f w.p w.i (z i i) = 1
    rw [diag i i (inv_mul_cancel _)]
    exact detector_one _ _ _
  · intro i j
    exact detector_bound _ _ _ w.count _ (phase i j).unit
  intro i j e hit
  obtain ⟨r,lo,hi,mom⟩ := first_order s b (safe i j) w.long en tiny (phase i j)
    (thin i j e) hit
  exact detector_small _ _ _ w.count w.pos w.half w.long w.good lo hi mom w.low w.room

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Multiply the Gram powers by the real detector. A factor two in its bound is absorbed by a slightly tighter ordinary correlation threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

theorem Screen.rank [Fintype I] (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (deg : orderDegree N t Q m ≤ M) (kp : 0 < k) (decay : a^N ≤ u^k)
    (pair : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ u ∨ Resonance J Q ((f i)⁻¹*f j))
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(u^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  obtain ⟨T,mem,diag,bound,hit⟩ := w.matrix s b en tiny f safe thin one rows
  have corr (i j : I) (ne : i ≠ j) : |⟪v i,v j⟫^k*T i j| ≤ u^k := by
    rw [abs_mul,abs_pow]
    rcases pair i j ne with e|e
    · have cap : |T i j| ≤ 2^k := (bound i j).trans
        (le_self_pow₀ (by norm_num) kp.ne')
      refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ |⟪v i,v j⟫|^k)).trans ?_
      rw [mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) e _
    have l : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) l)).trans
      ((hit i j ne e).trans decay)
  have g := polynomial_code (a := u) (stdOrthonormalBasis ℝ F) v unit p M k T
    (fun i => row_power_mono one deg (mem i)) diag corr
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at g
  exact g (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The entropy and tuple counts fit with a polynomial amount of slack. The interpolation power is much smaller than the order cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem width_pos (big : 6000001 ≤ t) : 0 < width t :=
  Nat.mul_pos (by decide) (pow_pos (by omega) _)

theorem width_le (big : 6000001 ≤ t) : width t ≤ t^5 := by
  rw [width,pow_succ' t 4]
  exact Nat.mul_le_mul_right _ (by omega)

theorem power_two (big : 6000001 ≤ t) (le : k ≤ 6000000) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem bin_price (big : 6000001 ≤ t) (q : Q ≤ t^560461) :
    binCount Q (width t) ≤ 2^(t^8) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^560462 := by
    have v : 0 < t^560461 := by positivity
    rw [pow_succ' t 560461]
    exact (show 256*Q+1 ≤ 257*t^560461 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : (256*Q+1)*(256*Q+1) ≤ 2^(t^2) :=
    (Nat.mul_le_mul a a).trans (by rw [← pow_add]; exact power_two big (by decide))
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (width_le big)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem bins_fit (big : 6000001 ≤ t) (q : Q ≤ t^560461) (dim : d ≤ t^3000001)
    (upper : h ≤ 2000000) :
    32*(d*t^h)*binCount Q (width t) ≤ 2^(t^12) := by
  have tp : 0 < t := by omega
  have a : 32*(d*t^h) ≤ 2^(t^2) := by
    refine (Nat.mul_le_mul (by omega : 32 ≤ t) (Nat.mul_le_mul_right _ dim)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by omega)
  refine (Nat.mul_le_mul a (bin_price big q)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide))

theorem tests_fit (big : 6000001 ≤ t) (q : Q ≤ t^560461) :
    Fintype.card (Fin Q × Bool) ≤ t^560462 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ t 560461]
  exact Nat.mul_le_mul q (by omega)

theorem test_count (big : 6000001 ≤ t) (q : Q ≤ t^560461)
    (lower : 560463 ≤ h) (d : ℕ) :
    d*2 * (1+Fintype.card (Fin Q × Bool)) ≤ d*t^h := by
  have e := tests_fit big q
  have v : 0 < t^560462 := by exact pow_pos (by omega) _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < t) lower)
  rw [pow_succ' t 560462]
  exact (show _ ≤ 4*t^560462 from (by omega : 2*(1+Fintype.card (Fin Q × Bool)) ≤ 4*t^560462)).trans
    (Nat.mul_le_mul_right _ (by omega))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The order cutoff contributes only once to the row degree. All remaining losses are small powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem degree_price (big : 6000001 ≤ t) (q : Q ≤ t^k) (d h : ℕ) :
    orderDegree (d*t^h) t Q (t^12) ≤ d*t^(h+k+19) := by
  unfold orderDegree
  calc
    _ = d * (2048 * width t * (t^12) * Q * t^h) := by ring
    _ ≤ d * (t * t^5 * t^12 * t^k * t^h) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (width_le big))) q))
    _ ≤ _ := by
      rw [← pow_succ',← pow_add,← pow_add,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem arc_sparse (big : 6000001 ≤ t) (high : 4 ≤ k) :
    64*width t*invPower t k^2 ≤ 1 := by
  have e : 64*(width t:ℝ) ≤ power t 6 := by
    unfold power
    rw [pow_succ' t 5]
    exact_mod_cast Nat.mul_le_mul (by omega : 64 ≤ t) (width_le big)
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul]
  exact e.trans (power_mono big (by omega))

theorem screen_price (big : 6000001 ≤ t) (q : Q ≤ t^560461) (np : 0 < N) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32))) ≤ tower t 3 := by
  have g : (↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32)) ≤ power t 560480 := by
    unfold power
    have h : t^12 * (width t * (128*Q*32)) ≤ t^560480 := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (width_le big)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 128 ≤ t) q) (by omega : 32 ≤ t)))).trans ?_
      rw [← pow_succ' t 560461,← pow_succ,← pow_add,← pow_add]
    exact_mod_cast h
  exact (mul_le_mul (weight_le np) g (by positivity) (by norm_num)).trans
    ((power_gain big (by decide : 560480 < 560481) (by norm_num)).trans
      (polynomial_le_tower big (by decide) 3 (by decide)))

theorem screen_room (big : 6000001 ≤ t) (q : Q ≤ t^560461) (np : 0 < N)
    (long : 3 < l) (span : l < j) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*(32/(tower t j))))) ≤
      (tower t l)⁻¹ := by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (screen_price big q np) (tower_pos _ _).le).trans
    (radix_product big (long.trans span) span)

theorem large_tower (big : 6000001 ≤ t) (h : 3 ≤ j) : 128 ≤ tower t j := by
  have u : (128:ℝ) ≤ t := by exact_mod_cast (by omega : 128 ≤ t)
  refine u.trans ?_
  simpa only [pow_one] using polynomial_le_tower big (by decide : 1 ≤ 10000000) j h

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A cubic power of the scale is enough per dimension for all the simultaneous tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {Q t h d : ℕ}

set_option exponentiation.threshold 25000000

theorem stamp_price (big : 6000001 ≤ t) (q : Q ≤ t^560461) (lower : 3 ≤ h)
    (bd : Fintype.card B = d*2) :
    Fintype.card (Finset B × (B → Stamp Q)) ≤ 2^(d*t^h) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^560462 := by
    have v : 0 < t^560461 := by positivity
    rw [pow_succ' t 560461]
    exact (show 256*Q+1 ≤ 257*t^560461 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : 2*Fintype.card (Stamp Q) ≤ 2^(t^2) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    refine (Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul a a)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by decide)
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,← mul_pow,bd]
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul,mul_comm (t^2),mul_assoc]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp lower

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! All independent choices are made before the relative matrix on which the detector is tested. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem build_screen {B : Type} [Fintype B] (bd : Fintype.card B = d*2)
    (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (qp : 0 < Q) (q : Q ≤ t^560461) (lower : 3 ≤ h) (upper : h ≤ 2000000)
    (high : 4 ≤ k) (long : 3 < l) (span : l < j) :
    Nonempty (Screen B Q (2^(t^j)) (d*t^h) (t^12) t (invPower t k) (tower t l)⁻¹) := by
  have tp : 0 < t := by omega
  have np : 0 < d*t^h := by positivity
  have wide := width_pos big
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [bd]; positivity)
  have ht : 128 ≤ 2^(t^j) := by
    have u := large_tower big (show 3 ≤ j by omega)
    unfold tower at u
    exact_mod_cast u
  obtain ⟨f⟩ := weighted_interpolator (Fin (width t)) ht qp np
    (by rw [Fintype.card_fin]; exact bins_fit big q dim upper)
  obtain ⟨p,g⟩ := bin_tuples big (tests_fit big q) (B := B) (N := d*t^h)
    (stamp_price big q lower bd)
  refine ⟨⟨f,p,g,⟨0,wide⟩,np,arc_sparse big high,?_,(inv_pos.mpr (tower_pos _ _)).le,
    ?_,by positivity⟩⟩
  · rw [show (↑(2^(t^j):ℕ):ℝ) = tower t j by simp [tower]]
    exact screen_room big q np long span
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (large_tower big long.le))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The same packing code accepts any cutoff and depth in the displayed ranges. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem Screen.card {i j l r : ℕ} (big : 6000001 ≤ t)
    (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (S : Finset I) (f : I → Rot E) (safe : EarlyFamily D J H Q S f) (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+r ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i+i))
    (deg : orderDegree N t Q m ≤ finrank ℝ E*t^r)
    (decay : a^N ≤ invPower t (i+1)^(finrank ℝ E*t^j))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J Q ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have tp : 0 < t := by omega
  have dp : 0 < finrank ℝ E := finrank_pos
  have small := filter_small big dp dim size deg room cap angle
  have h := w.rank s b en tiny (fun x : S => f x) (fun x y => safe x x.property y y.property)
    (fun x y e => thin x x.property y y.property (fun l => e (Subtype.ext l)))
    (fun x => v x) (fun x => unit x x.property) le_rfl (by positivity) decay
    (fun x y e => (pair x x.property y y.property (fun l => e (Subtype.ext l))).imp_left
      (fun g => (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
        (invPower_gain big (by omega) (by norm_num)))) small
  rw [Fintype.card_coe] at h
  exact h.trans (filter_price big dp dim size deg room cap hi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Order-two resonance filtering in a lower-dimensional projection, with a polynomial smaller than the singular minor. -/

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
variable {t e d j i f : ℕ}

open BGT.Gap.Power.Rotations.Shorter.Sketch.Spectrum
variable [Nontrivial E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem screen_arithmetic_CheapScreen {e : ℕ} (lo : 2104995 ≤ e) :
    4 ≤ (e - (Rotations.Shorter.splitAt e + 10)) / 2 := by
  unfold Rotations.Shorter.splitAt
  split <;> omega

theorem SafeFamily.cheap_count (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (smin : 1 ≤ i) (smax : i ≤ 3000001)
    (cap : j+5 ≤ 564360+1542200) (room : 1542222 ≤ j)
    (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (lo : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i-1+(i-1)))
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (close : ∀ x ∈ S, ∀ y ∈ S,
      |⟪v x,v y⟫| ≤ |tau (op ((R x)⁻¹*R y))| + 8*invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (by decide : 0 < 2)
    (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide : 560461 ≠ 0) _))
    (by decide : 3 ≤ 1542200) (by decide)
    (screen_arithmetic_CheapScreen scale.lo) (by decide : 3 < 564360)
    (by decide : 564360 < 564361)
  have safe : EarlyFamily D J (arcLength t) 2 S R := by
    intro x hx y hy
    have u := p x hx y hy
    exact ⟨u.central,fun k hk => u.powers k (hk.trans (Nat.mul_le_mul_right _ (openingPowers_two big)))⟩
  have deg := degree_price big (show 2 ≤ t^1 by rw [pow_one]; omega) (finrank ℝ E) 1542200
  have decay : (tower t 564360)⁻¹^(finrank ℝ E*t^1542200) ≤
      invPower t (i-1+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i-1) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) S R safe thin v unit scale.max size
    (by omega : 2+(1542200+1+19) ≤ j) lo hi angle deg decay ?_
  intro x hx y hy ne
  have m := EarlyOrbit.mem (safe x hx y hy) (by decide) (arcLength_pos t)
  rcases le_or_gt (bias J (((R x)⁻¹*R y)^2)) (1/100) with a|a
  · have u := b.low m (thin x hx y hy ne) a
    have y₀ := (Complex.abs_re_le_norm (ctau J (op ((R x)⁻¹*R y)))).trans u
    rw [show i-1+2=i+1 by omega]
    exact Or.inl ((close x hx y hy).trans ((add_le_add y₀ le_rfl).trans (gap_room big i)))
  exact Or.inr ⟨2,mem_Icc.mpr ⟨by decide,le_rfl⟩,a⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
