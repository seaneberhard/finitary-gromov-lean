/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotGramDisplacement
public import PowerGap.IntervalPilotGramTail
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.PilotPrelude

/-! Real arrays and Hilbert vectors have identical simultaneous displacements. -/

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


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (c : OrthonormalBasis (I → D) ℝ F)

def vector (T : (I → D) → ℝ) : F := ∑ x, T x • c x

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_at (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,c x⟫ = T x := by
  classical
  simp [vector,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_size (T : (I → D) → ℝ) :
    ‖vector c T‖^2 = energy T := by
  rw [← c.sum_sq_inner_left]
  simp only [vector_at,energy]

omit [FiniteDimensional ℝ E] in
theorem vector_turn (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,liftRot b c V (c x)⟫ = turn b V T x := by
  rw [lift_basis,← c.sum_inner_mul_inner,turn]
  exact sum_congr rfl fun y _ => by rw [vector_at,real_inner_comm,mono_entry,mul_comm]; rfl

omit [FiniteDimensional ℝ E] in
theorem vector_motion (T : (I → D) → ℝ) :
    ‖vector c T - liftRot b c V (vector c T)‖^2 = energy (fun x => T x - turn b V T x) := by
  rw [← (c.map (liftRot b c V)).sum_sq_inner_left,energy]
  refine sum_congr rfl fun x _ => ?_
  change ⟪vector c T - liftRot b c V (vector c T),liftRot b c V (c x)⟫^2 = _
  rw [inner_sub_left,LinearIsometryEquiv.inner_map_map,vector_at,vector_turn,sub_sq_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The projected covariance inequalities at a prescribed order. -/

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


set_option exponentiation.threshold 1200000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

def Tested (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (H : ℕ) (ε : ℝ) (T : (I → D) → ℝ) :=
  ∀ S : Finset I, S.card ≤ H → ∀ i : S,
    pureCut q S T ≤ 8*links b J K (.inl i) (doubled q S T) + ε

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pair tests for a reduced tensor using the previous order of exclusion. -/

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

theorem tier_tests [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    Tested b J K q (t^u) (tower t 9100)⁻¹ T := by
  intro S g i
  let c := EuclideanSpace.basisFun (S ⊕ S → D) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(u+1) := by
    have ord : 2*t^u ≤ t^(u+1) := (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' _ _).symm.le
    rw [Fintype.card_sum,Fintype.card_coe]
    omega
  have d : ‖vector c (reduced S T)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives l U) :
      ‖vector c (reduced S T) - liftRot b c V (vector c (reduced S T))‖ ≤
      ε := by
    apply le_of_sq_le_sq _
      tier.pos
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (fix V v)
  have e := tier_removal c a tier size (.inl i) rank good captures _ d w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Repeating every column over two dummy indices with reciprocal dimension normalization. -/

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

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

theorem duplicate [Nonempty D] (e : Z ≃ (D × D) × B)
    (T : A → B → ℝ) (U : A → Z → ℝ)
    (h : ∀ a j k b, U a (e.symm ((j,k),b)) = T a b / Fintype.card D) :
    mass U = mass T := by
  suffices pair U U = pair T T by rw [mass,this,mass]
  funext x y
  rw [pair,pair,← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,h,div_mul_div_comm,← sum_div,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul]
  field_simp


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Internal contractions reduce to the purity of a compressed array by Cauchy–Schwarz. -/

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

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [DecidableEq D] in
theorem within_trace (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T)) w =
      pair (shorten hi hj M T) T
        (twoFront D hi hj (w ∘ Sum.inl)).2 (w ∘ Sum.inr) := by
  simp only [traceAt,mirror,(mirrorL _ _ _).1,(mirrorL _ _ _).2,front_update hi hj,
    pair,shorten,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset A))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [DecidableEq D] in
theorem within_energy [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) :
    energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T))) =
      area (pair (shorten hi hj M T) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (twoFront D hi hj) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  exact compress_area (e := e) _ (fun w => congrArg (fun x : ℝ => x/Fintype.card D)
    (within_trace hi hj T M w))

theorem within_charge [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) :
    mass (shorten hi hj M (table q s T)) =
      pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) :=
  (duplicate (twoBack D hi hj) _ _ (fun x b a z => cut_shorten hi hj q T M x a b z)).symm

theorem within [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) (z : ℝ) :
    2*z*energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (doubled q s T)) ≤
      pureCut q s T + z^2*pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) := by
  let W := table q s T
  let G := shorten hi hj M W
  have g : area (pair G W) = area (pair W G) := by
    rw [pair_area,pair_area W G]
    simp only [mul_comm (pair (flip G) (flip G) _ _)]
  rw [doubled,within_energy hi hj,← within_charge hi hj,g]
  exact gram_amgm _ _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A cross pairing of the projected matrix is controlled by two smaller purities. -/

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

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [DecidableEq D] in
theorem cross_sum (M : D → D → ℝ) (f g : D → A → ℝ) :
    (∑ a, ∑ b, M a b * ∑ z, f a z*g b z) =
      ∑ a, ∑ z, (∑ b, M a b*g b z) * f a z := by
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => by ring

set_option maxHeartbeats 800000 in
omit [Fintype I] [DecidableEq D] in
theorem mirror_cross (hi : i ∈ s) (hj : j ∈ s)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ)
    (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inr ⟨j,hj⟩) (mirror (pair T T)) w =
      pair (thread A M ∘ removeRow hj T) (removeRow hi T)
        (peel D hj (w ∘ Sum.inr)).2 (peel D hi (w ∘ Sum.inl)).2 := by
  have g {k : I} (e : k ∈ s) (x : s → D) (a : D) :
      update x ⟨k,e⟩ a = (peel D e).symm (a,(peel D e x).2) :=
    (peel D e).eq_symm_apply.mpr (peel_update e x a)
  simp only [traceAt,mirror,(mirrorR _ _ _).1,(mirrorL _ _ _).1,
    (mirrorR _ _ _).2,(mirrorL _ _ _).2,pair,Function.comp_apply,
    thread,LinearMap.coe_mk,AddHom.coe_mk,removeRow,Fintype.sum_prod_type]
  simp only [g]
  exact cross_sum M (fun a => T ((peel D hi).symm (a,(peel D hi (w ∘ Sum.inl)).2)))
    (fun b => T ((peel D hj).symm (b,(peel D hj (w ∘ Sum.inr)).2)))

theorem across [Nonempty D] (hi : i ∈ s) (hj : j ∈ s) (T : (I → D) → ℝ)
    (q : Finset D) (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*energy (compress M (Sum.inl ⟨i,hi⟩) (Sum.inr ⟨j,hj⟩) (doubled q s T)) ≤
      r*(pureCut q (s.erase j) T + pureCut q (s.erase i) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (peel D hi) (peel D hj)).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
  have w := cross_cost M p cost (removeRow hj (table q s T)) (removeRow hi (table q s T))
  refine le_trans ?_ (w.trans (mul_le_mul_of_nonneg_left
    (add_le_add (remove_cost hj q T) (remove_cost hi q T)) p.le))
  refine le_of_eq (congrArg (fun x : ℝ => 2*x) (compress_area (e := e) _ (fun w => ?_)))
  exact congrArg (fun x : ℝ => x/Fintype.card D) (mirror_cross hi hj (table q s T) M w)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Contract in the unselected coordinates and sum over every available partner. -/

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

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem split_update {i : Vacant s} (a : D) (x : s → D) (y : Vacant s → D) :
    (splitSet s D).symm (x,update y i a) =
      update ((splitSet s D).symm (x,y)) i.val a := by
  let z := (splitSet s D).symm (x,y)
  have e : splitSet s D z = (x,y) := (splitSet _ _).apply_symm_apply _
  apply (splitSet s D).injective
  rw [(splitSet _ _).apply_symm_apply]
  apply Prod.ext
  · funext h
    have ne : h.val ≠ i.val := fun u => i.prop (u ▸ h.prop)
    change x h = update z i.val a h.val
    rw [update_of_ne ne]
    exact (congrArg (fun p => p.1 h) e).symm
  funext h
  change update y i a h = update z i.val a h.val
  by_cases u : h=i
  · subst h; rw [update_self,update_self]
  rw [update_of_ne u,update_of_ne (show h.val ≠ i.val from fun w => u (Subtype.ext w))]
  exact (congrArg (fun p => p.2 h) e).symm

omit [Fintype I] in
theorem cut_compress (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (M : D → D → ℝ) (i j : Vacant s) :
    table q s (compress M i.val j.val T) = compress M i j ∘ table q s T := by
  funext x y
  simp only [table,layout,Function.comp_apply,compress,LinearMap.coe_mk,AddHom.coe_mk,
    traceAt,split_update,← mul_div_assoc,mul_sum,mul_left_comm]

theorem vacant_frame [Nonempty D] (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (i : Vacant s) (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    ∑ j ∈ univ.erase i, pureCut q s (compress M i.val j.val T) ≤
      (u+(Fintype.card I:ℝ)*r)^2*pureCut q s T := by
  let w := (univ : Finset (Vacant s)).erase i
  have k : w.card ≤ Fintype.card I := (card_le_univ _).trans (Fintype.card_subtype_le _)
  simp only [pureCut,cut_compress q s T M i]
  rw [← sum_attach (univ.erase i)]
  refine le_trans (frame_bound (Y := fun _ : ↥w => (Vacant s → D)) (fun j => compress M i j.val)
    (r := u+(w.card:ℝ)*r) (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp)) (fun v => ?_)
    (table q s T)) ?_
  · exact (sum_attach w (fun j => energy (compress M i j v))).trans_le
      (compress_bessel (notMem_erase i univ) M rp price cost v)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (add_nonneg ((ap M).trans price) (mul_nonneg (Nat.cast_nonneg _) rp))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) rp)) 2) (mp _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Operator norms of pair matrices when restricted to selected axes. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem parse_energy (b : OrthonormalBasis D ℝ E) (x : E) :
    energy (fun i => ⟪x,b i⟫) = ‖x‖^2 := b.sum_sq_inner_left _

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem synth_energy (b : OrthonormalBasis D ℝ E) (x : D → ℝ) :
    ‖∑ i, x i • b i‖^2 = energy x := by
  classical
  rw [← parse_energy b]
  simp [energy,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [DecidableEq D] in
theorem colour_cost (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (x : D → ℝ) :
    energy (fun i => ∑ j, colours b J K v i j * x j) ≤
      (finrank ℝ E:ℝ)⁻¹*energy x := by
  let A := mat (unitTensor J K v)
  let z := ∑ j, x j • b j
  have w (i : D) : (∑ j, colours b J K v i j*x j) = ⟪A z,b i⟫ := by
    simp only [z,map_sum,map_smul,sum_inner,real_inner_smul_left,colours,A,mul_comm]
  simp_rw [w]
  rw [parse_energy,le_inv_mul_iff₀ (by positivity),← synth_energy b]
  have a : √(finrank ℝ E:ℝ)*‖A z‖ ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_left (A.le_opNorm z) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) (unit_flat s v))
  have u := pow_le_pow_left₀ (by positivity) a 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at u

theorem gate_bound (q : Finset D) (x : D → ℝ) :
    energy (fun i => gate q i*x i) ≤ energy x := by
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ q <;> simp [gate,h,sq_nonneg]

theorem clip_cost (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) (x : D → ℝ) :
    energy (fun i => ∑ j, clipped q (colours b J K v) i j * x j) ≤
      (finrank ℝ E:ℝ)⁻¹*energy x := by
  have w (i) : (∑ j, clipped q (colours b J K v) i j*x j) =
      gate q i * ∑ j, colours b J K v i j * (gate q j*x j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold clipped; ring
  simp_rw [w]
  exact (gate_bound _ _).trans ((colour_cost b s pos _ _).trans
    (mul_le_mul_of_nonneg_left (gate_bound _ _) (by positivity)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The squared Hilbert–Schmidt norm charged to a pair is at most the rank fraction of its support. -/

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

theorem clip_column (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) (y : D) :
    energy (fun x => clipped q (colours b J K v) x y) ≤
      if y ∈ q then (finrank ℝ E:ℝ)⁻¹ else 0 := by
  by_cases h : y ∈ q
  · rw [ite_eq_left h]
    simpa [diag,energy] using clip_cost b s pos v q (diag y)
  simp [clipped,gate,h,energy]

theorem clip_area (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) :
    area (clipped q (colours b J K v)) ≤ (q.card:ℝ)*(finrank ℝ E:ℝ)⁻¹ := by
  rw [← area_flip]
  refine (sum_le_sum (s := univ) (fun y _ => clip_column b s pos v q y)).trans_eq ?_
  rw [← sum_filter,show univ.filter (fun y => y ∈ q) = q by ext;simp,sum_const,nsmul_eq_mul]

theorem clip_one (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) :
    area (clipped q (colours b J K v)) ≤ 1 := by
  have p : (q.card:ℝ) ≤ (finrank ℝ E:ℝ) :=
    Nat.cast_le.mpr ((card_le_univ q).trans_eq (finrank_eq_card_basis b.toBasis).symm)
  exact (clip_area b s pos v q).trans
    ((mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ (finrank ℝ E:ℝ)⁻¹)).trans_eq
      (mul_inv_cancel₀ (by positivity)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Reindex the contraction tests by position and side. -/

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


theorem split_links {Z : Type} [Fintype Z] [DecidableEq Z]
    (i : Z) (f : Z ⊕ Z → ℝ) :
    ∑ j : {a // a ≠ Sum.inl (β := Z) i}, f j.val =
      (∑ j ∈ univ.erase i, f (.inl j)) + ∑ j, f (.inr j) := by
  rw [← sum_subtype (univ.erase (Sum.inl i)) (p := fun j => j ≠ .inl i) (by simp) f,
    sum_erase_eq_sub (mem_univ _),Fintype.sum_sum_type,sum_erase_eq_sub (mem_univ _)]
  ring

omit [Fintype I] in
theorem erase_val (i : S) (f : I → ℝ) :
    ∑ j ∈ univ.erase i, f j.val = ∑ j ∈ S.erase i.val, f j := by
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub i.property]
  exact congrArg (fun x => x - f i.val) (sum_attach S f)

theorem erase_small {Z : Type} [Fintype Z] [DecidableEq Z]
    (i : Z) (m : Fintype.card Z ≤ H) :
    ((univ.erase i).card:ℝ) ≤ H := by
  exact_mod_cast (card_le_univ _).trans m

theorem small_colours (J K : E →L[ℝ] E) : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
  exact_mod_cast (Fintype.card_fin _).le.trans (pair_dim J K)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Charges for internal and cross pairings involving a specified slot. -/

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


def charge (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (B : Finset I) (i j : I) :=
  ∑ v, pureCut q B (compress (clipped q (colours b J K v)) i j T)

theorem charge_nonneg (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (B : Finset I) (i j : I) : 0 ≤ charge b J K q T B i j :=
  sum_nonneg fun _ _ => cut_nonneg _ _ _

def costAt (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (S : Finset I) (i : S) (j : S ⊕ S) :=
  ∑ v, energy (compress (colours b J K v) (.inl i) j (doubled q S T))

theorem one_within [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (J K : E →L[ℝ] E) (q : Finset D) (T : (I → D) → ℝ) {i j : S} (h : j ≠ i) (z : ℝ) :
    2*z*costAt b J K q T S i (.inl j) ≤ 4*pureCut q S T +
      z^2*charge b J K q T ((S.erase i.val).erase j.val) i.val j.val := by
  have k : j.val ∈ S.erase i.val := mem_erase.mpr ⟨fun w => h (Subtype.ext w),j.property⟩
  have w := sum_le_sum (s := univ) fun v _ =>
    within i.property k T q (colours b J K v) z
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at w
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_right (small_colours J K)
    (cut_nonneg _ _ _)) le_rfl)

theorem one_across [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ) (i j : S) :
    costAt b J K q T S i (.inr j) ≤ 2*(finrank ℝ E:ℝ)⁻¹*
      (pureCut q (S.erase j.val) T + pureCut q (S.erase i.val) T) := by
  have w := sum_le_sum (s := univ) fun v _ =>
    across i.property j.property T q (colours b J K v)
      (inv_pos.mpr (Nat.cast_pos.mpr pos)) (colour_cost b s pos v)
  simp only [sum_const,card_univ,nsmul_eq_mul] at w
  rw [← mul_sum] at w
  have x := w.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (by positivity) (add_nonneg (cut_nonneg _ _ _) (cut_nonneg _ _ _))))
  unfold costAt
  linarith only [x]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Row and column contributions at a nominated slot of the doubled matrix. -/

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


def incident (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (B : Finset I) :=
  ∑ j ∈ B, charge b J K q T (B.erase j) i j

def faces (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) :=
  ∑ j ∈ S, pureCut q (S.erase j) T

theorem incident_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (B : Finset I) : 0 ≤ incident b J K q T i B :=
  sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _ _ _

theorem faces_pos (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) : 0 ≤ faces q T S :=
  sum_nonneg fun _ _ => cut_nonneg _ _ _

theorem total_within [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (J K : E →L[ℝ] E) (q : Finset D) (T : (I → D) → ℝ) (i : S) (m : S.card ≤ H) (z : ℝ) :
    2*z*(∑ j ∈ univ.erase i, costAt b J K q T S i (.inl j)) ≤
      H*(4*pureCut q S T) + z^2*incident b J K q T i.val (S.erase i.val) := by
  have w := sum_le_sum fun j (hj : j ∈ univ.erase i) =>
    one_within b J K q T (mem_erase.mp hj).1 z
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at w
  have y := erase_val i (fun j => charge b J K q T ((S.erase i.val).erase j) i.val j)
  rw [y] at w
  have x := erase_small i ((Fintype.card_coe _).le.trans m)
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_right x
    (mul_nonneg (by norm_num) (cut_nonneg _ _ _))) le_rfl)

theorem total_across [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ) (i : S) :
    ∑ j, costAt b J K q T S i (.inr j) ≤ 2*(finrank ℝ E:ℝ)⁻¹*
      (faces q T S + S.card*pureCut q (S.erase i.val) T) := by
  have w := sum_le_sum (s := univ) fun j _ => one_across b s pos q T i j
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at w
  have y : ∑ j : S, pureCut q (S.erase j.val) T = faces q T S :=
    sum_attach S (fun j => pureCut q (S.erase j) T)
  rwa [y] at w

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Removal of one or two positions in a tested array. -/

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


theorem tested_at {i : I} (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 8*((∑ j ∈ univ.erase (⟨i,hi⟩ : S), costAt b J K q T S ⟨i,hi⟩ (.inl j)) +
      ∑ j, costAt b J K q T S ⟨i,hi⟩ (.inr j)) + ε := by
  have a := g S m ⟨i,hi⟩
  rw [links,Fintype.sum_prod_type] at a
  rw [← split_links (⟨i,hi⟩ : S) (costAt b J K q T S ⟨i,hi⟩)]
  exact a

theorem absorb_row {a b c d e f z : ℝ} (p : 0 < z)
    (x : a ≤ 8*(b+c) + e)
    (y : 2*(32*z)*b ≤ z*(4*a) + (32*z)^2*d) (w : c ≤ 2*f) :
    a ≤ 256*z*d + 32*f + 2*e := by
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left x p.le,y,mul_le_mul_of_nonneg_left w p.le]

theorem rule [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*H*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr ((card_pos.mpr ⟨i,hi⟩).trans_le m))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ m _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The generating function of an array indexed by subsets. -/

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

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

def weight (β : ℝ) (f : Finset I → ℝ) := ∑ S, β^S.card*f S

def omitOne (i : I) (f : Finset I → ℝ) (S : Finset I) := if i ∈ S then 0 else f S

def mark (i : I) (f : Finset I → ℝ) (B : Finset I) := omitOne i (fun S => f (insert i S)) B

def surplus (f : Finset I → ℝ) (S : Finset I) := if S = ∅ then 0 else f S

omit [DecidableEq I] in
theorem weight_le (p : 0 ≤ β) (h : ∀ S, f S ≤ g S) : weight β f ≤ weight β g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (pow_nonneg p _)

omit [DecidableEq I] in
theorem weight_pos (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) : 0 ≤ weight β f :=
  sum_nonneg fun S _ => mul_nonneg (pow_nonneg p _) (h S)

omit [DecidableEq I] in
theorem weight_add (β : ℝ) (f g : Finset I → ℝ) :
    weight β (fun S => f S + g S) = weight β f + weight β g := by
  simp only [weight,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem weight_mul (β u : ℝ) (f : Finset I → ℝ) :
    weight β (fun S => u * f S) = u * weight β f := by
  simp only [weight,mul_sum,mul_left_comm u]

omit [DecidableEq I] in
theorem weight_sum {Z : Type} [Fintype Z] (β : ℝ) (f : Z → Finset I → ℝ) :
    weight β (fun S => ∑ i, f i S) = ∑ i, weight β (f i) := by
  simp only [weight,mul_sum]
  exact sum_comm

theorem weight_surplus (β : ℝ) (f : Finset I → ℝ) :
    weight β (surplus f) = weight β f - f ∅ := by
  rw [weight,weight,← sum_erase_add _ _ (mem_univ (∅ : Finset I)),
    ← sum_erase_add univ (fun S => β^S.card*f S) (mem_univ (∅ : Finset I))]
  simp only [surplus,ite_true,mul_zero,add_zero,card_empty,pow_zero,one_mul,add_sub_cancel_right]
  exact sum_congr rfl fun S h => by rw [ite_eq_right (mem_erase.mp h).1]

theorem weight_omit (p : 0 ≤ β) (i : I) (h : ∀ S, 0 ≤ f S) :
    weight β (omitOne i f) ≤ weight β f := by
  apply weight_le p
  intro S
  unfold omitOne
  split
  · exact h _
  exact le_rfl

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
