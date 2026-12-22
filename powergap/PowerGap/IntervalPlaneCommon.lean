/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalAnchoredCover
public import PowerGap.IntervalCoreTrace
public import PowerGap.IntervalDiscReturnStart
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalNearScalar
public import PowerGap.IntervalProjectedSkew
public import PowerGap.PilotPrelude
public import PowerGap.SkewCut

/-! The same singular cutoff controls both sides of all pair differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


theorem core_cut (h : ‖vec (A-1)‖^2 ≤ 10*r) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ 160*r ∧ ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 := by
  apply small_singular (by norm_num)
  rw [← vec_square]
  push_cast
  exact h.trans_eq (by ring)

theorem core_right (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ) :
    ‖(op V-op U)*Pᗮ.starProjection‖ ≤ 2*δ+‖op V-op U‖/4 := by
  let X := op V-op U
  have eq : X*A = (op V-1)*A-(op U-1)*A := by
    rw [← sub_mul,sub_sub_sub_cancel_right]
  have s : ‖X*A‖ ≤ 2*δ := by
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add v u)
  have w : X*Pᗮ.starProjection = (X*A)*Pᗮ.starProjection-X*((A-1)*Pᗮ.starProjection) := by
    rw [← mul_assoc X (A-1),mul_sub,mul_one,sub_mul (X*A) X]
    abel
  change ‖X*Pᗮ.starProjection‖ ≤ _
  rw [w]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Pᗮ.starProjection_norm_le).trans s)) ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left p (norm_nonneg _)).trans_eq
    (by rw [← div_eq_mul_one_div]))

theorem core_compression (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ)
    (v' : ‖(op V⁻¹-1)*A‖ ≤ δ) (u' : ‖(op U⁻¹-1)*A‖ ≤ δ)
    (rec : ‖compression P V-compression P U‖ ≤ δ) :
    ‖op V-op U‖ ≤ 10*δ := by
  let X := op V-op U
  have a := core_right p v u
  have b := core_right p v' u'
  rw [← adj_op_inv,← adj_op_inv,← map_sub,adjoint.norm_map,
    ← proj_adj Pᗮ,← transpose_mul,adjoint.norm_map] at b
  have eq : X = P.starProjection*X*P.starProjection +
      Pᗮ.starProjection*X*P.starProjection+X*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub X 1 _,mul_one]
    abel
  have g := (norm_mul_le (Pᗮ.starProjection*X) P.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans b)
  have h : ‖X‖ ≤ (δ+(2*δ+‖op V-op U‖/4))+(2*δ+‖op V-op U‖/4) := by
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (compression_projected rec) g)) a)
  unfold X at h
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! On the high spectral subspace of AA* a left approximate identity acts almost trivially. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem co_plane (small : ‖vec (A-1)‖^2 ≤ 10*r)
    (low : ‖adjoint A * Pᗮ.starProjection‖ ≤ 1/2) :
    finrank ℝ Pᗮ ≤ 160*r := by
  have z : ‖vec (adjoint A-1)‖^2 ≤ 10*r := by
    rwa [← (show adjoint (1:E →L[ℝ] E) = 1 from adj_id),
      ← map_sub,vec_adjoint]
  obtain ⟨Q,h,q⟩ := core_cut z
  by_contra! more
  have a := P.finrank_add_finrank_orthogonal
  obtain ⟨x,u,w⟩ := perp_unit ((add_rank_bound P Q).trans_lt (by omega))
  have f := orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) u
  have k := orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) u
  have y := ((adjoint A * Pᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  have v := (((adjoint A-1) * Qᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr f,w,mul_one] at y
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr k,sub_apply,one_apply_eq_self,
    w,mul_one,norm_sub_rev] at v
  have c := norm_sub_le_norm_sub_add_norm_sub x (adjoint A x) 0
  rw [sub_zero,sub_zero] at c
  linarith only [y,v,w,c]

theorem active_projection (cut : HighCut (adjoint F*F) P B g)
    (small : ‖F‖ ≤ 1) (fix : ‖A * adjoint F‖ ≤ δ) :
    ‖A * P.starProjection‖ ≤ δ*g⁻¹*g⁻¹ := by
  have e := cut.commutes (X := adjoint F*F) rfl
  rw [← cut.normalize,e,← mul_assoc,← mul_assoc,← mul_assoc]
  have h := (norm_mul_le (A*adjoint F) F).trans
    ((mul_le_of_le_one_right (norm_nonneg _) small).trans fix)
  have k := (norm_mul_le (A*adjoint F*F) B).trans
    (mul_le_mul h cut.bound (norm_nonneg _) ((norm_nonneg _).trans h))
  exact (norm_mul_le _ _).trans (mul_le_mul k cut.bound (norm_nonneg _)
    ((norm_nonneg _).trans k))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Short products remain close to a scalar. The scalar is fixed by testing one vector outside both exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


variable [DecidableEq (Rot E)]

def CoreAccess (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ) (C : Finset (Rot E)) :=
  ∀ k ≤ m, ∀ V ∈ C^k, EarlyOrbit D J H 1 V

def CoreGuard (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ)
    (S : Finset I) (R : I → Rot E) :=
  ∃ C : Finset (Rot E), (∀ i ∈ S, ∀ j ∈ S, (R i)⁻¹ * R j ∈ C) ∧ CoreAccess D J H m C

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.subset (p : CoreAccess D J H m C) {A : Finset (Rot E)} (sub : A ⊆ C) :
    CoreAccess D J H m A :=
  fun k hk V hV => p k hk V (pow_subset_pow_left sub hV)

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.one (p : CoreAccess D J H m C) (pm : 0 < m) (v : V ∈ C) :
    EarlyOrbit D J H 1 V := p 1 pm V (by rwa [pow_one])

variable [Nontrivial E]
theorem CoreAccess.words (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (dim : 4*r < finrank ℝ E)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η))
    (le : k ≤ m) (w : V ∈ C^k) :
    1/100 < bias J V ∧ NearOn V 1 r (5*k*η) := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    subst V
    refine ⟨?_,⊥,by simp,?_⟩
    · simp only [bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
      norm_num
    intro x _
    simp
  | succ k ih =>
    rw [pow_succ] at w
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp w
    have pk := p k (by omega) U u
    have pv := p.one (by omega) v
    obtain ⟨x,j⟩ := ih (by omega) u
    have hi := bias_step s nn tiny (b.upper U (pk.mem (by decide) ph) x)
      (b.upper V (pv.mem (by decide) ph) (base V v).1)
    have g := p (k+1) le (U*V) (by rw [pow_succ]; exact mul_mem_mul u v)
    obtain ⟨z,_,q⟩ := NearOn.arc s g b ph nn tiny few pos room hi
    refine ⟨hi,?_⟩
    rw [Nat.cast_succ,show 5*((k:ℝ)+1)*η = (5*(k:ℝ)*η+3*η)+2*η by ring]
    exact (j.mult (base V v).2).realign q s (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A descent by midpoints, keeping the distance to the identity bounded after arbitrary continuations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


def blend (A B : E →L[ℝ] E) := ((1:ℝ)/2) • (A+B)

theorem blend_energy (A B : E →L[ℝ] E) :
    ‖vec (blend A B)‖^2 + ‖vec (A-B)‖^2/4 = (‖vec A‖^2+‖vec B‖^2)/2 := by
  rw [blend,vec_smul,vec_add,vec_sub,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem blend_step (A B M : E →L[ℝ] E)
    (x : ‖vec (M*A-1)‖^2 ≤ a) (y : ‖vec (M*B-1)‖^2 ≤ a) :
    ‖vec (M*blend A B-1)‖^2 ≤ a := by
  have e : M*blend A B-1 = blend (M*A-1) (M*B-1) := by
    rw [blend,blend,mul_smul_comm,mul_add]
    module
  rw [e]
  linarith only [blend_energy (M*A-1) (M*B-1),x,y,sq_nonneg ‖vec ((M*A-1)-(M*B-1))‖]

theorem blend_save [Nontrivial E] (V : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (notFixed : δ < ‖vec (op V*A-A)‖) :
    ‖vec (blend (op V*A) A)‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have h : ‖vec (op V*A)‖^2 = ‖vec A‖^2 := by rw [vec_scale,vec_scale,frame_left]
  linarith only [h,blend_energy (op V*A) A,pow_le_pow_left₀ pos notFixed.le 2]

theorem norm_lt_vec (A : E →L[ℝ] E) : ‖A‖ ≤ ‖vec A‖ := by
  have g := mat.le_opNorm (vec A)
  rw [mat_vec] at g
  exact g.trans (mul_le_of_le_one_left (norm_nonneg _) mat_bound)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Either a common nearly fixed map exists, or a midpoint walk would have negative squared norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_average (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1, by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! All products have small Hilbert–Schmidt displacement. Midpoint descent then gives one common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


variable [Nontrivial E] [DecidableEq (Rot E)]

structure CoreBudget (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ε η δ : ℝ) (H m r : ℕ) : Prop where
  powers : 0 < H
  steps : 0 < m
  nn : 0 ≤ ε
  tiny : ε ≤ 1/100
  few : 3000*(dR E*ε^2) ≤ r
  scale : 0 ≤ η
  room : 8/H ≤ η^2
  dim : 4*r < finrank ℝ E
  walk : (finrank ℝ E:ℝ) * (5*m*η)^2 ≤ r
  tol : 0 ≤ δ
  many : 4*(finrank ℝ E:ℝ) < m*δ^2

theorem CoreAccess.common (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ (A : E →L[ℝ] E) (P : Submodule ℝ E), finrank ℝ P ≤ 160*r ∧
      ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  obtain ⟨A,c,f⟩ := core_average z.tol z.many short
  obtain ⟨P,o,w⟩ := core_cut c
  exact ⟨A,P,o,w,f⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Once phases agree, nearness to the identity survives conjugation and implies small normalized distance. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem NearOn.pull (a : NearOn V 1 r η) (U : Rot E) :
    NearOn (U⁻¹*V*U) 1 r η := by
  obtain ⟨P,g,p⟩ := a
  refine ⟨P.map (op U⁻¹).toLinearMap,(finrank_map_le _ _).trans g,?_⟩
  intro x hx
  have h : U x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have w := (mem_orthogonal _ _).mp hx (op U⁻¹ y)
      (show op U⁻¹ y ∈ P.map (op U⁻¹).toLinearMap from ⟨y,hy,rfl⟩)
    rw [← adj_op_inv,adjoint_inner_left] at w
    exact w
  have f := p (U x) h
  rw [U.norm_map] at f
  change ‖U.symm (V (U x)) - x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply]

variable [Nontrivial E]

theorem close_high (J : E →L[ℝ] E) (p : separation U V ≤ 1) :
    1/100 < bias J (U⁻¹*V) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) p 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at a
  exact lt_of_lt_of_le (by linarith only [a]) (real_le_bias J _)

theorem NearOn.frame_close (a : NearOn (U⁻¹*V) 1 r η) (nn : 0 ≤ η)
    (ep : 0 ≤ ε) (small : 8*r + 2*dR E*η^2 ≤ dR E*ε^2) :
    separation U V ≤ ε := by
  have f := a.energy nn
  rw [vec_scale] at f
  apply le_of_sq_le_sq _ ep
  rw [← separation_left U⁻¹,inv_mul_cancel,separation_symm,separation_eq,map_one]
  exact le_of_mul_le_mul_left (f.trans small) dR_pos

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A contraction pointwise almost fixed by a short family of products. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_contraction (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖A‖ ≤ 1 ∧ ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1,opNorm_le_bound _ zero_le_one (fun x => by simp),by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,f,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A f g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_,?_⟩
      · rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
        have r := (norm_add_le (op V*A) A).trans (add_le_add (mul_small (norm_op V) f) f)
        linarith only [r]
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,_,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A simultaneous contraction for every aligned word in a controlled set. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem CoreAccess.stable (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  exact core_contraction z.tol z.many short

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Combine the phase selection, coarse separation and simultaneous contraction bounds. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

structure ArcControl (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (Rot E)] (C : Finset (Rot E))
    (J K : E →L[ℝ] E) (r : ℕ) (η δ ρ : ℝ) : Prop where
  scalar : ScalarList J K
  access : ∃ (D : Finset (Rot E)) (H m : ℕ) (ε θ : ℝ), CoreAccess D J H m C ∧
    Early D J ε θ ∧ CoreBudget E ε η δ H m r
  scale : 0 ≤ ρ
  small : ρ ≤ 1
  fit : 8*((r+r:ℕ):ℝ) + 2*dR E*(3*η)^2 ≤ dR E*ρ^2
  fraction : 320*(r:ℝ) ≤ dR E

theorem ArcControl.phase (g : ArcControl E C J K r η δ ρ) (c : V ∈ C)
    (high : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  exact NearOn.arc g.scalar (p.one z.steps c) b z.powers z.nn z.tiny z.few z.scale z.room high

omit [Nontrivial E] in
theorem ArcControl.nonneg (g : ArcControl E C J K r η δ ρ) : 0 ≤ η := by
  obtain ⟨_,_,_,_,_,_,_,z⟩ := g.access
  exact z.scale

theorem ArcControl.near (g : ArcControl E C J K r η δ ρ)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : separation U V ≤ ρ :=
  a.frame_close (mul_nonneg (by norm_num) g.nonneg) g.scale g.fit

theorem ArcControl.stable (g : ArcControl E C J K r η δ ρ) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖frame (A-1)‖^2 ≤ 1/32 ∧
      ∀ V ∈ C, NearOn V 1 (r+r) (3*η) → ‖(op V-1)*A‖ ≤ δ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  refine ⟨A,f,?_,fun V v a => h V (mem_filter.mpr ⟨v,a⟩)⟩
  rw [vec_scale] at a
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  linarith only [a,g.fraction]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Averaging under conjugation preserves a family of left almost-identities on a contraction. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem blend_bound (p : ‖A‖ ≤ a) (q : ‖B‖ ≤ a) : ‖blend A B‖ ≤ a := by
  rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A B,p,q]

variable [Nontrivial E]

theorem conjugate_blend (U : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (ex : δ < commError A U) :
    let X := blend (op U*A*op U⁻¹) A
    ‖X‖ ≤ ‖A‖ ∧ ‖vec (X-1)‖^2 ≤ ‖vec (A-1)‖^2 ∧
      ‖vec X‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have iso (M : E →L[ℝ] E) : ‖vec (op U*M*op U⁻¹)‖^2 = ‖vec M‖^2 := by
    rw [vec_scale,vec_scale,frame_right,frame_left]
  refine ⟨blend_bound (by rw [op_right,op_left]) le_rfl,?_,?_⟩
  · have z := iso (A-1)
    rw [mul_sub,mul_one,sub_mul,← map_mul,mul_inv_cancel,map_one] at z
    have y := blend_step (op U*A*op U⁻¹) A 1 (a := ‖vec (A-1)‖^2)
      (by rw [one_mul]; exact z.le) (by rw [one_mul])
    rwa [one_mul] at y
  rw [commError_as_conjugate,norm_sub_rev] at ex
  have h := pow_le_pow_left₀ pos (ex.le.trans (norm_lt_vec _)) 2
  linarith only [iso A,blend_energy (op U*A*op U⁻¹) A,h]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem blend_restrict (p : ‖B * op U * A‖ ≤ ε) (q : ‖B*A‖ ≤ ε) :
    ‖B * blend (op U*A*op U⁻¹) A‖ ≤ ε := by
  rw [blend,mul_smul_comm,mul_add,← mul_assoc B (op U*A),← mul_assoc B (op U)]
  exact blend_bound (by rw [op_right]; exact p) q

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Conjugation descent with a reserve of short translates for each approximate identity. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def Active (C D : Finset (Rot E)) (m : ℕ) (ε : ℝ) (A : E →L[ℝ] E) :=
  ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ C, ‖(op W-1)*op U*A‖ ≤ ε

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Active.blend (active : Active C D (j+1) ε A) (v : V ∈ D) :
    Active C D j ε (blend (op V*A*op V⁻¹) A) := by
  intro i hi U u W w
  apply blend_restrict _ (active i (by omega) U u W w)
  rw [mul_assoc (op W-1),← map_mul]
  exact active (i+1) (by omega) (U*V) (by rw [pow_succ]; exact mul_mem_mul u v) W w

theorem Active.smooth (active : Active C D m ε A)
    (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 1) (close : ‖vec (A-1)‖^2 ≤ a) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧
      (∀ W ∈ C, ‖(op W-1)*B‖ ≤ ε) ∧ ∀ U ∈ D, commError B U ≤ δ := by
  by_contra! bad
  have move (k : ℕ) (le : k ≤ m) : ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧ Active C D (m-k) ε B ∧
      ‖vec B‖^2 + k*δ^2/4 ≤ finrank ℝ E := by
    induction k with
    | zero =>
      refine ⟨A,bound,close,active,?_⟩
      simpa using (vec_bound A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) bound))
    | succ k ih =>
      obtain ⟨B,b,g,z,f⟩ := ih (by omega)
      have eq (W : Rot E) (w : W ∈ C) : ‖(op W-1)*B‖ ≤ ε := by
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A common contraction almost commuting with all generators and fixed on the left by all the near identities. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem ArcControl.active (g : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      (∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  obtain ⟨T,H,k,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  let F := S.filter (fun V => NearOn V 1 (r+r) (3*η))
  have t : Active F D m δ A := by
    intro i hi U u W v
    obtain ⟨q,e⟩ := mem_filter.mp v
    have x := h (U⁻¹*W*U) (mem_filter.mpr ⟨conjugates i hi U u W q,e.pull U⟩)
    rw [← op_left U] at x
    rw [← mul_assoc,mul_sub,mul_one,← map_mul,← mul_assoc,
      mul_inv_cancel_left,map_mul] at x
    rwa [sub_mul,one_mul]
  obtain ⟨B,x,y,w,q⟩ := t.smooth z.tol many f a
  exact ⟨B,x,y,fun V v hn => w V (mem_filter.mpr ⟨v,hn⟩),q⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A single large plane is nearly invariant and controls all the near identities. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

structure CommonPlane (D S : Finset (Rot E)) (P : Submodule ℝ E) (r : ℕ) (η ε : ℝ) : Prop where
  codim : finrank ℝ Pᗮ ≤ 160*r
  active : ∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*P.starProjection‖ ≤ ε
  invariant : ∀ U ∈ D, commError P.starProjection U ≤ ε

theorem ArcControl.plane (arc : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, CommonPlane D S P r η ε := by
  obtain ⟨A,b,f,w,t⟩ := arc.active conjugates many
  obtain ⟨P,B,h⟩ := gram_cut (adjoint A) pos small
  have v : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map A).le.trans b
  have z := h.tiny.trans (Real.sqrt_le_iff.mpr
    ⟨by norm_num,low.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)⟩)
  refine ⟨P,co_plane f z,?_,?_⟩
  · intro W u y
    apply le_trans _ scale
    apply active_projection h v
    rw [adjoint_adjoint]
    exact w W u y
  intro U u
  have p := commError_gram v ((commError_adjoint A U).le.trans (t U u))
  exact (h.proj (op U)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ g⁻¹))
    (sq_nonneg _)).trans cut)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
