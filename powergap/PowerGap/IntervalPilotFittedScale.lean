/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiagonalNorm
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotGramDisplacement
public import PowerGap.IntervalPilotGramTarget
public import PowerGap.IntervalPilotResponse
public import PowerGap.IntervalPilotTraceCost
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude

/-! Control of the sample padding at an admissible order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1200000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_pad (big : 6000001 ≤ t) {D : Type} [Fintype D] [Nonempty D] {M : Type}
    [Fintype M] [Nonempty M] (ord : Fintype.card I ≤ t^l) (rg : TierRange l m k u a)
    (dim : t^k ≤ Fintype.card D) :
    (Fintype.card I:ℝ)*(2 / Fintype.card (M × (WalshBits D → Bool))) ≤ 1/2 := by
  have x := rg.order
  have y := rg.dim
  have a : 4*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ((pow_succ' t l).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by omega : l+1 ≤ k)).trans (dim.trans
        ((bits_fit _).le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have g : (4:ℝ)*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by exact_mod_cast a
  linarith only [g]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Change of basis on the retained slots and on the contracted slots, in either order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

def retainedRows (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :=
  ∑ x, twinKernel b V a x • v ((splitSet s D).symm (x,u))

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem twin_slices (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :
    twinApply b v V ((splitSet s D).symm (a,u)) =
      twinApply b (retainedRows b s v V a) V u := by
  rw [twinApply,twinApply,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [retainedRows,smul_sum,smul_smul,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem twin_slices_dot (V : Rot E) (a c : s → D) (i : D) :
    ∑ z, ⟪twinShift b v V ((splitSet s D).symm (c,z)),b i⟫ •
      V (twinShift b v V ((splitSet s D).symm (a,z))) =
    ∑ z, ⟪retainedRows b s v V c z,V (b i)⟫ • retainedRows b s v V a z := by
  have e (p : E) : ⟪V.symm p,b i⟫ = ⟪p,V (b i)⟫ := by
    rw [← V.inner_map_map (V.symm p) (b i),V.apply_symm_apply]
  simp only [twinShift,V.apply_symm_apply,e,twin_slices]
  exact twin_paired _ _ _ _ _

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq D] in
theorem retained_pairs (V : Rot E) (a c : s → D) (z : {k // k ∉ s} → D) (u : E) :
    ⟪retainedRows b s v V c z,u⟫ • retainedRows b s v V a z =
      ∑ x, ∑ y, (twinKernel b V a x*twinKernel b V c y) •
       (⟪v ((splitSet s D).symm (y,z)),u⟫ • v ((splitSet s D).symm (x,z))) := by
  simp only [retainedRows,sum_inner,real_inner_smul_left,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [smul_smul,sum_mul,sum_smul]
  exact sum_congr rfl fun y _ => by ring_nf

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A change in the initial unit tensor changes its reduced density by at most twice as much. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {X A B D E : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem mixedMass_bound (e : X ≃ A × B) (v w : X → E) :
    mixedMass e v w ≤ (∑ x, ‖v x‖^2)*(∑ x, ‖w x‖^2) := by
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),← e.symm.sum_comp (fun x => ‖w x‖^2),
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_mul_sum,mixedMass,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  have q : ‖mixedRows e v w (a,c)‖ ≤
      ∑ z : B, ‖v (e.symm (a,z))‖ * ‖w (e.symm (c,z))‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_tmul,le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)

variable {I F : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def twinMixed (b : OrthonormalBasis D ℝ E) (s : Finset I) (v w : (I → D) → E)
    (x : Twin s → D) : E :=
  mat (mixedRows (splitSet s D) v w (twinEquiv s D x).1) (b (twinEquiv s D x).2)

theorem twin_mixed_norm (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E) :
    ‖pack c (twinMixed b s v w)‖^2 = mixedMass (splitSet s D) v w := by
  rw [pack_norm,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [mixedMass,twinMixed,Equiv.apply_symm_apply,pair_norm b]

theorem twin_distance (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E)
    (nv : ∑ x, ‖v x‖^2 ≤ 1) (nw : ∑ x, ‖w x‖^2 ≤ 1) :
    ‖pack c (twinRows b s v) - pack c (twinRows b s w)‖ ≤ 2*√(∑ x, ‖v x-w x‖^2) := by
  let f := fun x => v x-w x
  have e : pack c (twinRows b s v) - pack c (twinRows b s w) =
      pack c (twinMixed b s f v) + pack c (twinMixed b s w f) := by
    apply mat_injective
    ext z
    rw [← c.sum_repr' z,map_sum,map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,map_smul]
    congr 1
    simp only [map_sub,map_add,sub_apply,add_apply,pack_at,twinRows,twinMixed,mixedRows_basis,
      f,inner_sub_left,smul_sub,sub_smul,sum_sub_distrib]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
    exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_right (by positivity) nv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
  exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_left (by positivity) nw)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rotating the reduced density is equivalent to rotating the full tensor before discarding the other slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

omit [DecidableEq D] in
theorem twin_apply_expand (V : Rot E) (x : Twin s → D) :
    twinApply b (twinRows b s v) V x =
      ∑ a, ∑ c, (twinKernel b V (twinEquiv s D x).1.1 a *
        twinKernel b V (twinEquiv s D x).1.2 c) •
        mat (mixedRows (splitSet s D) v v (a,c)) (V (b (twinEquiv s D x).2)) := by
  rw [twinApply,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [twin_expand b s,twinRows,Equiv.apply_symm_apply,mul_smul]
  have h (q : E) (T : E →L[ℝ] E) :
      ∑ i, ⟪q,b i⟫ • T (b i) = T q := by
    conv => rhs; rw [← b.sum_repr' q,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,real_inner_comm]
  rw [← smul_sum,← smul_sum,h]

theorem twin_equivariant (V : Rot E) (x : Twin s → D) :
    V (twinRows b s (twinShift b v V) x) = twinApply b (twinRows b s v) V x := by
  rw [twin_apply_expand b s,twinRows,mixedRows_basis,map_sum]
  simp only [map_smul,twin_slices_dot b s v V,retained_pairs]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← smul_sum]
  congr 1
  simp only [mixedRows,mat_pure,map_sum,_root_.sum_apply,InnerProductSpace.rankOne_apply]

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_change (V : Rot E) (x : I → D) :
    ‖v x-twinShift b v V x‖ = ‖entryLoss b v V x‖ := by
  rw [← V.norm_map (v x-_)]
  simp only [map_sub,twinShift,V.apply_symm_apply,entryLoss,twinApply,test,twinKernel]
  exact norm_sub_rev _ _

theorem twin_motion {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (c : OrthonormalBasis (I → D) ℝ F)
    (d : OrthonormalBasis (Twin s → D) ℝ G)
    (V : Rot E) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    ‖pack d (twinRows b s v)-rotateFirst b d V (pack d (twinRows b s v))‖ ≤
      2*‖pack c v-rotateFirst b c V (pack c v)‖ := by
  have h := twin_distance b s d v (twinShift b v V) norm
    ((twinShift_norm b v V).le.trans norm)
  simp_rw [twin_change b v V] at h
  rw [← displacement b c,Real.sqrt_sq (norm_nonneg _)] at h
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [displacement,pair_norm d]
  refine sum_le_sum fun x _ => ?_
  simp only [map_sub,sub_apply,pack_at]
  change ‖twinApply b (twinRows b s v) V x - V (twinRows b s v x)‖^2 ≤ _
  rw [← twin_equivariant,← map_sub,V.norm_map,norm_sub_rev]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Adjoin the output index as one more scalar variable. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def optionSlots (I D : Type) : (Option I → D) ≃ D × (I → D) :=
  Equiv.piOptionEquivProd

def scalars (x : Option I → D) := ⟪v (x ∘ some), b (x none)⟫

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_energy : energy (scalars b v) = ∑ x, ‖v x‖^2 := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact b.sum_sq_inner_left (v x)

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_turn (V : Rot E) :
    turn b V (scalars b v) = scalars b (twinShift b v V) := by
  funext x
  rw [turn,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm,scalars]
  have eq (u : E) : ⟪V.symm u,b (x none)⟫ = ⟪V (b (x none)),u⟫ := by
    rw [← V.inner_map_map (V.symm u) (b (x none)),V.apply_symm_apply,real_inner_comm]
  rw [twinShift,eq,twinApply,inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_right,← b.sum_inner_mul_inner,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [twinKernel,Fintype.prod_option]
  change (⟪V (b (x none)), b z⟫ * twinKernel b V (x ∘ some) y) * ⟪v y, b z⟫ = _
  rw [real_inner_comm (v y) (b z)]
  ring

theorem scalar_motion {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (V : Rot E) (ε : ℝ) (fix : 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) :
    4*energy (fun x => scalars b v x - turn b V (scalars b v) x) ≤ ε^2 := by
  rw [scalar_turn]
  have eq : (fun x => scalars b v x - scalars b (twinShift b v V) x) =
      scalars b (fun y => v y - twinShift b v V y) :=
    funext fun x => (inner_sub_left _ _ _).symm
  rw [eq,scalar_energy]
  simp_rw [twin_change b v V]
  rw [← displacement b c]
  linarith only [pow_le_pow_left₀ (by positivity) fix 2]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first covariance bounds the energy on the excluded coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

theorem gate_raw (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D) :
    energy (slotGate w none (scalars b v)) ≤ w.card * ‖mat (raw v)‖ := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type]
  change ∑ a, ∑ x, (gate w a * ⟪v x,b a⟫)^2 ≤ _
  have e (a : D) : ∑ x, (gate w a * ⟪v x,b a⟫)^2 =
      if a ∈ w then ⟪mat (raw v) (b a),b a⟫ else 0 := by
    by_cases h : a ∈ w <;> simp [gate,h,mat_inner,raw,sum_inner,inner_tmul,sq]
  simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply (sum_le_sum (g := fun _ => ‖mat (raw v)‖) fun a _ => ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul]
  exact (real_inner_le_norm _ _).trans (by
    rw [b.orthonormal.1 a,mul_one]
    exact ((mat (raw v)).le_opNorm (b a)).trans_eq (by rw [b.orthonormal.1 a,mul_one]))

theorem gate_flat (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D)
    (pos : 0 < finrank ℝ E) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10) :
    energy (slotGate w none (scalars b v)) ≤ 10*w.card*(finrank ℝ E:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr pos)]
  have m := mul_le_mul_of_nonneg_right (gate_raw b v w) (Nat.cast_nonneg (finrank ℝ E) : (0:ℝ) ≤ _)
  linarith only [m,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg w.card)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first-slot trace conditions become vanishing contractions at the extra index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

open Function

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem option_update (x : Option I → D) (j : I) (a d : D) :
    update (update x none a) (some j) d ∘ some =
      (splitAt j D).symm (d,fun u => x (some u.val)) := by
  apply (splitAt j D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · exact update_self _ _ _
  funext i
  change update (update x none a) (some j) d (some i.val) = x (some i.val)
  rw [update_of_ne (by simp [i.prop]),update_of_ne (by simp)]

omit [Fintype I] [DecidableEq D] in
theorem option_trace (j : I) (u : UnitIndex J K) (x : Option I → D) :
    traceAt (colours b J K u) none (some j) (scalars b v) x =
      ⟪unitTensor J K u,reframe (splitAt j D) b v (fun k => x (some k.val))⟫ := by
  rw [traceAt,sum_comm,pair_inner b]
  refine sum_congr rfl fun d _ => ?_
  rw [reframe,pack_at,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [scalars,option_update,update_of_ne (by simp : (none : Option I) ≠ some j),
    update_self,real_inner_comm (v _)]
  rfl

omit [DecidableEq D] [Fintype I] in
theorem scalar_harmonic
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    HarmAt b J K (scalars b v) none := by
  intro j ne u x
  cases j with
  | none => exact False.elim (ne rfl)
  | some j =>
    rw [option_trace]
    have m : unitTensor J K u ∈ pairSpace J K := (stdOrthonormalBasis ℝ (pairSpace J K) u).prop
    obtain ⟨⟨a,c,d,e⟩,w⟩ := m
    rw [← w]
    exact harm j _ a c d e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Split the extra slot from any row set that contains it. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def included (S : Finset I) : Option S ≃ (↥(insertNone S)) where
  toFun
    | none => ⟨none,by simp⟩
    | some i => ⟨some i.val,some_mem_insertNone.mpr i.prop⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some j,h⟩ => some ⟨j,some_mem_insertNone.mp h⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|j,h⟩ <;> rfl

def excluded (S : Finset I) : Vacant S ≃ Vacant (insertNone S) where
  toFun i := ⟨some i.val,fun h => i.prop (some_mem_insertNone.mp h)⟩
  invFun
    | ⟨none,h⟩ => False.elim (h (by simp))
    | ⟨some j,h⟩ => ⟨j,fun k => h (some_mem_insertNone.mpr k)⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_|j,h⟩
    · exact False.elim (h (by simp))
    rfl

def rowSlots (S : Finset I) (D : Type) : (insertNone S → D) ≃ D × (S → D) :=
  (Equiv.arrowCongr (included S).symm (Equiv.refl D)).trans (optionSlots _ _)

def colSlots (S : Finset I) (D : Type) : (Vacant (insertNone S) → D) ≃ (Vacant S → D) :=
  Equiv.arrowCongr (excluded S).symm (Equiv.refl D)

omit [Fintype I] [Fintype D] [DecidableEq I] in
theorem mask_option (q : Finset D) (S : Finset I) (x : insertNone S → D) :
    mask q x = gate q (rowSlots S D x).1 * mask q (rowSlots S D x).2 := by
  rw [mask,← (included S).prod_comp,Fintype.prod_option]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_option (S : Finset I) (x : insertNone S → D) (y : Vacant (insertNone S) → D) :
    (splitSet (insertNone S) D).symm (x,y) ∘ some =
      (splitSet S D).symm ((rowSlots S D x).2,colSlots S D y) := by
  have e := (splitSet (insertNone S) D).apply_symm_apply (x,y)
  apply (splitSet S D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact congrArg (fun p => p.1 (included S (some i))) e
  exact congrArg (fun p => p.2 (excluded S j)) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Projecting the output and the selected input slots in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def outputRows (S : Finset I) (x : (S → D) × D) (y : Vacant S → D) :=
  ⟪v ((splitSet S D).symm (x.1,y)), b x.2⟫

omit [DecidableEq D] in
theorem output_mass (S : Finset I) :
    mass (outputRows b v S) = purity (splitSet S D) v := by
  have e (x y : S → D) (i j : D) :
      pair (outputRows b v S) (outputRows b v S) (x,i) (y,j) =
        ⟪mat (mixedRows (splitSet S D) v v (x,y)) (b j), b i⟫ := by
    rw [pair,mixedRows_basis,sum_inner]
    exact sum_congr rfl fun z _ => by rw [real_inner_smul_left,mul_comm];rfl
  rw [← mixedMass_self,mixedMass,Fintype.sum_prod_type,mass,area,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [energy,Fintype.sum_prod_type,e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm,pair_norm b]
  exact sum_congr rfl fun j _ => b.sum_sq_inner_left _

omit [Fintype I] [Fintype D] in
theorem split_walsh (q : Finset D) (S : Finset I) (x : S → D) (y : Vacant S → D) :
    walshMask q S ((splitSet S D).symm (x,y)) = mask q x := by
  rw [walshMask,prod_subtype _ (p := fun j => j ∈ S) (fun _ => Iff.rfl),mask]
  have h := (splitSet S D).apply_symm_apply (x,y)
  exact prod_congr rfl fun i _ => congrArg (fun p => gate q (p.1 i)) h

theorem scalar_purity (S : Finset I) (h : Aligned b q P) :
    values q (scalars b v) (insertNone S) =
      purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) := by
  rw [← output_mass b,values,pureCut]
  refine mass_equiv ((rowSlots S D).trans (Equiv.prodComm _ _)) (colSlots S D) fun x y => ?_
  have k : (splitSet (insertNone S) D).symm (x,y) none = (rowSlots S D x).1 :=
    congrArg (fun p => p.1 (included S none)) ((splitSet (insertNone S) D).apply_symm_apply (x,y))
  have a (u w : E) : ⟪Pᗮ.starProjection u,w⟫ = ⟪u,Pᗮ.starProjection w⟫ :=
    Pᗮ.starProjection_isSymmetric u w
  simp only [table,layout,scalars,mask_option,k,split_option,outputRows,screened,split_walsh,
    Equiv.trans_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    Function.comp_apply,real_inner_smul_left,a]
  rw [h,real_inner_smul_right]
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recover the screened purity sum in the original tensor indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

theorem option_sum {β : ℝ} (p : 0 ≤ β) (h : Aligned b q P) :
    ∑ S ∈ (univ : Finset I).powerset.erase ∅, β^S.card*
        purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) ≤
      weight β (surplus (mark none (values q (scalars b v)))) := by
  let f : Finset I → Finset (Option I) := fun S => S.map Function.Embedding.some
  let T := (univ : Finset I).powerset.erase ∅
  let g (S : Finset (Option I)) := β^S.card*surplus (mark none (values q (scalars b v))) S
  have w : ∑ B ∈ T.image f, g B ≤ ∑ B, g B := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun B _ _ => mul_nonneg (pow_nonneg p _)
      (surplus_pos (mark_pos _ (values_pos q (scalars b v))) B)
  rw [sum_image (fun _ _ _ _ e => Finset.map_inj.mp e)] at w
  refine le_trans (le_of_eq ?_) w
  refine sum_congr rfl fun S hs => ?_
  have a : f S ≠ ∅ := by simpa [f] using (mem_erase.mp hs).1
  have c : none ∉ f S := by simp [f]
  have d : insert none (f S) = insertNone S := by
    ext o
    cases o <;> simp [f]
  dsimp only [g]
  rw [← scalar_purity b v S h,surplus,ite_eq_right a,mark,omitOne,ite_eq_right c,d]
  simp only [card_map]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Variance of the sampled covariance with a variable order of tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}

theorem tier_variance (a : Ready big n h l U J K)
    {u : ℕ} {ε : ℝ} (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    (univ.expect fun u : I → Table (Fin (t^m)) D =>
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2) ≤
        (power t 300521)⁻¹ * samplingScale (power t 300001) (finrank ℝ E) / 2 := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have w := screened_variance (Fin (t^m)) tag ((forbidden J K Q)ᗮ.starProjection ∘ v)
  rw [Fintype.card_fin] at w
  have p : 0 ≤ 2/power t m := div_nonneg (by norm_num) (power_pos big _).le
  refine w.trans ((option_sum b v p good).trans ?_)
  have count : Fintype.card (Option I) ≤ 2*t^L := by
    rw [Fintype.card_option]
    have := Nat.one_le_pow L t tp
    omega
  have y := tier_purity a tier rg dim count rank good captures
    ((scalar_energy b v).le.trans norm) (gate_flat b v _ (by exact (pow_pos tp k).trans_le dim) flat)
    (scalar_harmonic b v harm)
    (fun V hv => scalar_motion b v c V _ (fix V hv))
  exact variance_target big ((power_pos big _).trans_le (Nat.cast_le.mpr dim)) y

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Select the simultaneous lists of signed test vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}
theorem tier_lists (a : Ready big n h l U J K)
    {u : ℕ} {ε : ℝ} (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    ∃ u : I → Table (Fin (t^m)) D,
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2 ≤
        (power t 300521)⁻¹ * samplingScale (power t 300001) (finrank ℝ E) ∧
      padEnergy (taggedRows f u) v ≤
        4*Fintype.card (I → Fin (t^m) × (WalshBits D → Bool)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have e := tier_variance c a tier rg dim ord rank good captures norm flat fix harm tag
  have d := dim.trans_eq (Module.finrank_eq_card_basis b.toBasis)
  have en := walsh_pad_bound (Fin (t^m)) tag norm (tier_pad big ord rg d)
  have dp := (power_pos big _).trans_le (Nat.cast_le.mpr dim : power t k ≤ (finrank ℝ E:ℝ))
  have p := mul_pos (inv_pos.mpr (power_pos big 300521)) (div_pos (power_pos big 300001) dp)
  obtain ⟨u,x,y⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) v) e en
  exact ⟨u,x.trans_eq (mul_div_cancel₀ _ (by norm_num)),y.trans_eq (by ring)⟩
end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The projected variance allows a spectral cut of rank at most the dimension divided by t to power 511. -/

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

variable {t d r : ℕ}

theorem fitted_scale (big : 6000001 ≤ t) (x : ℝ) :
    (x * power t 300001 * (power t 300521)⁻¹) * power t 520 = x := by
  rw [mul_assoc x,← div_eq_mul_inv, mul_assoc,div_mul_eq_mul_div,power_mul,
    div_self (power_pos big 300521).ne',mul_one]

theorem combined_fitted_scale (big : 6000001 ≤ t) {x y : ℝ} {u : ℕ}
    (rank : power t (u+570) ≤ x) (fit : y*power t 520 ≤ x) :
    (2*power t (u+50) + 2*y)*power t 519 ≤ x := by
  have a := (power_gain big (by omega : (u+50)+519 < (u+570))
    (by norm_num : (4:ℝ) ≤ 6000001)).trans rank
  rw [← power_mul] at a
  have b := power_gain big (by decide : 519 < 520)
    (by norm_num : (4:ℝ) ≤ 6000001)
  by_cases h : 0 ≤ y
  · linarith only [a,fit,mul_le_mul_of_nonneg_left b h]
  linarith only [a,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (power_pos big 519).le,
    (power_pos big _).le.trans rank]

open ContinuousLinearMap TensorProduct
variable {X L E : Type} [Finite L] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E} {i h : ℕ} {big : 6000001 ≤ t}
  {v : X → E} {Y : E ⊗[ℝ] E}

theorem sampled_fitted (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 20760))
    (near : ‖Y-raw v‖^2 ≤
      (power t 300521)⁻¹ * samplingScale (power t 300001) (finrank ℝ E)) :
    ‖vec (defect Y)‖^2 * power t 519 ≤ (finrank ℝ E:ℝ) := by
  let d : ℝ := finrank ℝ E
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have e : vec (defect Y) = vec (defect (raw v)) + d • (raw v-Y) := by
    simp only [defect,vec_sub,vec_smul,vec_mat,d,smul_sub]
    abel
  have h : power t ((splitSize t (finrank ℝ E))+570) ≤ (finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (split_power big a.rank (by omega))
  have b : ‖d • (raw v-Y)‖^2 * power t 520 ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg dp,mul_pow,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (scale_cancel ((power_pos big _).trans_le h) near)
      (power_pos big _).le).trans_eq (fitted_scale big d)
  rw [e]
  exact (mul_le_mul_of_nonneg_right ((norm_pair_sq _ _).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (defect_fit a norm flat fixed) (by norm_num : (0:ℝ) ≤ 2)) _))
    (power_pos big _).le).trans (combined_fitted_scale big h b)

theorem fitted_rank (big : 6000001 ≤ t) {p q : ℕ}
    (rank : t^287396 ≤ d) (cost : p*t^511 ≤ d) (w : q ≤ t^(splitSize t d)) :
    (p+2*q)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : q*t^509 ≤ d := by
    refine (Nat.mul_le_mul_right _ w).trans ?_
    rw [← pow_add]
    exact split_power big rank (by omega)
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (q*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
