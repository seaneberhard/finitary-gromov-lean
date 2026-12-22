/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedPieces
public import PowerGap.IntervalPilotDiagonalNorm
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotGramDisplacement
public import PowerGap.IntervalPilotGramWeight
public import PowerGap.IntervalPilotTierSchedule
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude
public import PowerGap.StrongStages

/-! The unnormalized partial trace costs at most two powers of the dimension in squared error. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

theorem DiagonalLift.contract_error (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T H : E ⊗[ℝ] Tail (f.inc i) D) (G : E ⊗[ℝ] Tail i D)
    (eq : ∀ x, entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * f.contract q (entries b (f.inc i) H) x) :
    energy (fun x => shadow q (f.contract q (entries b (f.inc i) T)) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x) ≤
      (Fintype.card D:ℝ)^2 * ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  let z x a := mask q x * entries b (f.inc i) (T-H) (f.fill a x)
  have e (x : I → D) : shadow q (f.contract q (entries b (f.inc i) T)) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x = ∑ a ∈ qᶜ, z x a := by
    simp only [eq,shadow,contract,z,entries_sub,← sum_sub_distrib,← mul_sum,← mul_sub]
  have u (x : I → D) : (∑ a ∈ qᶜ, z x a)^2 ≤ (qᶜ.card:ℝ)*∑ a ∈ qᶜ, z x a^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq qᶜ (fun _ => (1:ℝ)) (z x)
  simp only [energy,e]
  refine (sum_le_sum (fun x _ => u x)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => f.slice_error h (T-H) a))
    (by positivity : 0 ≤ (qᶜ.card:ℝ))).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast card_le_univ qᶜ) _) (sq_nonneg _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Test the reduced tensor before restricting the omitted coordinates to their common diagonal. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

theorem DiagonalLift.estimate [Nonempty D] (f : DiagonalLift I W D)
    (s : ScalarList J K) (h : Aligned b q (forbidden J K Q)) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card
      ({a // a ≠ i} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ))
    (T H : E ⊗[ℝ] Tail (f.inc i) D) (a : H ∈ inserts b (tails (f.inc i) D) J K) :
    energy (shadow q (f.contract q (entries b (f.inc i) T))) ≤
      8*links b J K i (shadow q (f.contract q (entries b (f.inc i) T))) +
      (Fintype.card D:ℝ)^2 * ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  obtain ⟨G,g,eq⟩ := f.contracted s h H a
  have e := f.contract_error h T H G eq
  rw [energy_sub,entries_energy] at e
  simp only [masked_entry h, ← mul_assoc, overlap] at e
  linarith only [e, projected_large b s pos small room G g,
    test_insertions b s pos small (shadow q (f.contract q (entries b (f.inc i) T))) G g]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply the smaller-order exclusion before contracting the two omitted slots. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {u : ℕ} {ε : ℝ}

set_option maxHeartbeats 500000 in
theorem DiagonalLift.removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : DiagonalLift I W D) (c : OrthonormalBasis (W → D) ℝ F)
    (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (ord : Fintype.card W ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (f.contract q (fun x => ⟪T,c x⟫))) ≤ 8*links b J K i (shadow q (f.contract q (fun x => ⟪T,c x⟫)))
      + (Fintype.card D:ℝ)^2 * (tower t 9100)⁻¹ := by
  obtain ⟨pos,sm,size,_⟩ := tier_space tier.bound a ord (f.inc i) rank
  obtain ⟨_,small,_,room⟩ := tier_space tier.bound a
    ((Fintype.card_le_of_injective f.inc f.inj).trans ord) i rank
  let d := tails (f.inc i) D
  have move : InPlace b d l U (focusAt b c (f.inc i) T) ε := by
    intro V v
    unfold d
    rw [← focus_rotate, ← map_sub,LinearIsometryEquiv.norm_map]
    exact fix V v
  have w : ‖focusAt b c (f.inc i) T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨H,hH,e⟩ := tier_fit b d a tier.prev ((Fintype.card_subtype_le _).trans ord) tier.cap tier.pos
    (inserts_stable b d a.left a.right) (fun _ => inserts_orth b d)
    (tier_protected b d tier.bound a.units pos sm big tier.room size) captures w move
  have z := (f.estimate a.units good pos small room (focusAt b c (f.inc i) T) H hH).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (sq_nonneg _)))
  rwa [show entries b (f.inc i) (focusAt b c (f.inc i) T) = fun x => ⟪T,c x⟫ from funext (entries_focus b c (f.inc i) T)] at z


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A covariance test with one extra pair of slots controls the restricted tensor on every set omitting the marked slot. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem tier_diagonal [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2)
    (S : Finset I) (hi : i ∈ S) (g : S.card ≤ t^u+1) (j : ↥(S.erase i)) :
    pureCut q (S.erase i) (slotGate qᶜ i T) ≤
      8*links b J K (.inl j) (doubled q (S.erase i) (slotGate qᶜ i T)) +
      (Fintype.card D:ℝ)^2*(tower t 9100)⁻¹ := by
  let c := EuclideanSpace.basisFun (S ⊕ S → D) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(u+1) := by
    have p : 1 ≤ t^u := one_le_pow₀ (by omega)
    have ord : 4*t^u ≤ t^(u+1) := (Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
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
  have e := (diagonalRows D hi).removal c a tier size (.inl j) rank good captures _ d w
  rw [purity_eq_energy]
  simpa only [vector_at,diagonal_reduced hi,reduced_shadow] using e


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A subset including the marked slot has zero good projection for the restricted tensor. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

theorem gate_zero (S : Finset I) (hi : i ∈ S) (q : Finset D) (T : (I → D) → ℝ) :
    pureCut q S (slotGate qᶜ i T) = 0 := by
  have z (x : S → D) (y : Vacant S → D) : table q S (slotGate qᶜ i T) x y = 0 := by
    let j : S := ⟨i,hi⟩
    have e : (splitSet S D).symm (x,y) i = x j :=
      congrArg (fun p => p.1 j) ((splitSet S D).apply_symm_apply (x,y))
    rw [table,layout,slotGate,e,mask_first q j]
    by_cases p : x j ∈ q <;> simp [gate,p]
  simp [pureCut,mass,pair,area,energy,z]

theorem gate_energy (w : Finset D) (i : I) (T : (I → D) → ℝ) :
    energy (slotGate w i T) ≤ energy T := by
  refine sum_le_sum fun x _ => ?_
  by_cases p : x i ∈ w
  · simp [slotGate,gate,p]
  simp [slotGate,gate,p,sq_nonneg]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The restricted tensor satisfies every ordinary contraction test although the exceptional projection need not preserve the original tolerance. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem diagonal_tests [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (i : I) (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    Tested b J K q (t^u) ((Fintype.card D:ℝ)^2*(tower t 9100)⁻¹) (slotGate qᶜ i T) := by
  intro S hs j
  by_cases z : i ∈ S
  · rw [gate_zero S z]
    have p := tower_pos t 9100
    exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ep _)) (by positivity)
  have w := tier_diagonal a tier rank good captures norm fix (insert i S) (mem_insert_self _ _)
    (by rw [card_insert_of_notMem z]; omega)
  rw [erase_insert z] at w
  exact w j

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Keep the squared energy of the restricted tensor in the sum over all subsets. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {H : ℕ} {β ε : ℝ} {T : (I → D) → ℝ}

theorem restricted_square [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β)
    (small : ordinaryCost β (finrank ℝ E) (Fintype.card I) ≤ 1/2)
    {u : ℝ} (cheap : energy T ≤ u) :
    weight β (values q T) ≤ 2*(u^2 + weight β (dust (I := I) H)) := by
  have a := ordinary s pos g norm err ord p
  rw [weight_surplus] at a
  have e : values q T ∅ ≤ u^2 :=
    (cut_energy _ _ _).trans (pow_le_pow_left₀ (ep T) cheap _)
  have w := mul_le_mul_of_nonneg_right small (weight_pos p (values_pos q T))
  linarith only [a,e,w]

theorem diagonal_incident [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) (p : 0 ≤ β)
    {w : ℝ} (cheap : weight β (values q (slotGate qᶜ i T)) ≤ w) :
    weight β (omitOne i (incident b J K q T i)) ≤
      β*(4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*w) := by
  rw [← down_owed,down_weight]
  refine mul_le_mul_of_nonneg_left ?_ p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap (by positivity :
    0 ≤ 4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2))
  rw [← weight_mul]
  exact weight_le p (masked_fee s pos h g)
end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The tail on the restricted tensor is small enough even after multiplication by the marked coefficient. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {H : ℕ} {d r j β η δ u e : ℝ}

theorem Ledger.restricted_pay (c : Ledger H β d j 0 η)
    (rp : 0 ≤ r) (rank : r ≤ d) (jp : 1 ≤ j) (slots : j ≤ d) (ud : η ≤ δ)
    (paid : β*(r+j)^2*d⁻¹*u^2 ≤ δ) (tail : d*e ≤ η) (epos : 0 ≤ e) :
    β*(r+j)^2*d⁻¹*(2*(u^2+e)) ≤ 3*δ := by
  have p := c.base
  have dp := zero_lt_one.trans_le c.size
  have b : 8*β ≤ 1 := by
    have v := le_mul_of_one_le_left (sq_nonneg β) jp
    nlinarith only [v,c.pairs,c.tiny]
  have q := pow_le_pow_left₀ (by linarith only [rp,jp] : 0 ≤ r+j) (add_le_add rank slots) 2
  have h : β*(r+j)^2*d⁻¹*(2*e) ≤ η := by
    calc
      _ ≤ β*(d+d)^2*d⁻¹*(2*e) := by gcongr
      _ = (8*β)*(d*e) := by field_simp; ring
      _ ≤ 1*(d*e) := mul_le_mul_of_nonneg_right b (by positivity)
      _ ≤ η := by simpa only [one_mul] using tail
  linarith only [paid,h,ud]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The variance bound with the squared exceptional proportion for every remainder. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem diagonal_close [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (harm : HarmAt b J K T i)
    {η δ u : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) 0 η) (ud : η ≤ δ)
    (mask : energy (slotGate qᶜ i T) ≤ u)
    {ε' : ℝ} (g' : Tested b J K q H ε' (slotGate qᶜ i T)) (err' : 2*ε' ≤ ((2:ℝ)^H)⁻¹)
    (pay : β*(qᶜ.card+Fintype.card I:ℝ)^2*(finrank ℝ E:ℝ)⁻¹*u^2 ≤ δ)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*weight (2*β) (dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * weight β (surplus (mark i (values q T))) ≤ 10000000*δ := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨_,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have w' := restricted_square s pos g' ((gate_energy _ _ _).trans norm) err' ord np c.price mask
  have v := steady_sum s pos g norm err (diagonal_incident s pos h harm np w') p
  have small : weight (2*β) (surplus (values q T)) ≤ 51001*η :=
    y.trans (by linarith only [c.cost,e])
  have jp : (1:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩ : 0 < Fintype.card I)
  have rank : (qᶜ.card:ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (card_le_univ qᶜ).trans_eq (Module.finrank_eq_card_basis b.toBasis).symm
  have cost := c.restricted_pay (by positivity) rank jp (by exact_mod_cast ord) ud pay tail
    (weight_pos np (dust_pos (I := I) H))
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.steady (weight_pos p (surplus_pos (mark_pos i (values_pos q T)))) w ud cost
    small (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v



end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! There is room for the cost of taking the extra trace in the error term. -/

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

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 1500000

variable {t d u : ℕ}

theorem diagonal_dust (lo : 3 ≤ u) (hi : u ≤ 9050) (big : 6000001 ≤ t)
    (dim : d ≤ t^300001) :
    2*((d:ℝ)^2*(tower t 9100)⁻¹) ≤ ((2:ℝ)^(t^u))⁻¹ := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have h := tower_pos t u
  change _ ≤ (tower t u)⁻¹
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) h,one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul m
    (pow_le_pow_left₀ (by positivity) (projected_dim big dim u (by omega)) 2)
      (sq_nonneg _) h.le) h.le).trans ?_
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Admissible costs for the sampling calculation at a variable test depth. -/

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
set_option exponentiation.threshold 1500000
variable {t d j k l m a u : ℕ}

structure TierRange (l m k u a : ℕ) : Prop where
  grade : 285349 ≤ a
  dim : 287396 ≤ k
  order : l ≤ 20530
  samples : m ≤ 300001
  cutoff : l < (u-1)+m
  two : l+1500 < m+m
  one : l+1500 < m+k
  basic : l+l+1500 < m+k
  empty : a+a+(a+a)+530 < m+k+(k+k)

theorem tier_ledger (big : 6000001 ≤ t) (rg : TierRange l m k u a)
    (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    Ledger (t^u) (2/power t m) d j 0 (power t 1500)⁻¹ := by
  have p : 0 < t := by omega
  have slots : (j:ℝ) ≤ 2*power t l := by unfold power; exact_mod_cast count
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have x : (0:ℝ)+j ≤ 8*power t l := by linarith only [slots,power_pos big l]
  refine ⟨one_le_pow₀ p,div_nonneg (by norm_num) (power_pos big _).le,
    (power_one big _).trans g,Nat.cast_nonneg _,?_,tier_pair big slots rg.two,
    tier_cross big slots g rg.one,tier_harmonic big le_rfl x g rg.basic⟩
  rw [← one_div]
  have b : (1000000:ℝ) ≤ power t 1500 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 1499 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (1000000:ℝ) ≤ 6000001*6000001).trans z
  exact one_div_le_one_div_of_le (by norm_num) b

theorem tier_pay (big : 6000001 ≤ t) {r : ℕ} (ex : r ≤ 4*t^a)
    (rg : TierRange l m k u a) (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    (2/power t m)*(r+j:ℝ)^2*(d:ℝ)⁻¹*
      (10*(r:ℝ)*(d:ℝ)⁻¹)^2 ≤ (power t 530)⁻¹ := by
  have p : 0 < t := by omega
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have v := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
    (rg.order.trans (by have := rg.grade; omega : 20530 ≤ a))))
  have x : (r:ℝ)+j ≤ 8*power t a := by
    unfold power
    exact_mod_cast (by omega : r+j ≤ 8*t^a)
  exact empty_cost big (Nat.cast_nonneg r) x (by unfold power; exact_mod_cast ex) g rg.empty

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pay all terms of the projected sum using the previous order of exclusion. -/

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

theorem tier_purity [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (count : Fintype.card I ≤ 2*t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : energy T ≤ 1)
    (budget : energy (slotGate qᶜ i T) ≤ 10*qᶜ.card*(finrank ℝ E:ℝ)⁻¹) (harm : HarmAt b J K T i)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    (finrank ℝ E:ℝ)*weight (2/power t m) (surplus (mark i (values q T))) ≤
      10000000*(power t 530)⁻¹ := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp k).trans_le dim
  have small : Fintype.card I ≤ finrank ℝ E := by
    have x := rg.order
    have y := rg.dim
    exact count.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' t L).symm.le.trans ((Nat.pow_le_pow_right tp (by omega : L+1 ≤ k)).trans dim)))
  have g := tier_tests a tier rank good captures norm fix
  have ex := good.count.trans ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank))
  have c := tier_ledger big rg dim count
  obtain ⟨err,low⟩ := tier_dust tier.low tier.bound big a.dim
  have g' := diagonal_tests a tier rank good captures norm i fix
  have e' := diagonal_dust tier.low tier.bound big
    ((Module.finrank_eq_card_basis b.toBasis).symm.le.trans a.dim)
  exact diagonal_close a.units pos g norm err small good harm c
    (inv_anti₀ (power_pos big _) (power_mono big (by decide))) budget g' e' (tier_pay big ex rg dim count) low
    (tier_tail tier.low big a.dim c.base
      (tier_ceiling big (by unfold power; exact_mod_cast count) rg.cutoff))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The deterministic repetitions also pay for the appended coordinate probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem walsh_pad_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : I → D) :
    (univ.expect fun u : I → Table M D => rowGram (paddedRow (taggedRows f u)) x y) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * diag x y := by
  simp only [rowGram,taggedRows,padded_inner]
  rw [mean_prod (fun i (w : Table M D) =>
    Fintype.card (M × (L → Bool)) * gram (tagged f w) (x i) (y i) + diag (x i) (y i))]
  simp only [expect_add_distrib,← mul_expect,mean_tagged M h,Fintype.expect_const,
    ← add_one_mul,prod_mul_distrib,diag_prod,prod_const,card_univ]

theorem walsh_pad_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * ∑ x, ‖v x‖^2 := by
  simp only [padEnergy,row_energy,quad,expect_sum_comm,← expect_mul,walsh_pad_mean M h, mul_assoc]
  simp [diag,ite_mul,mul_sum]

theorem walsh_pad_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card (M × (L → Bool))) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) ≤
      2*Fintype.card (I → M × (L → Bool)) := by
  have a : (Fintype.card I:ℝ)*(1 / Fintype.card (M × (L → Bool))) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fit
  rw [walsh_pad_total M h,Fintype.card_fun,Nat.cast_pow]
  refine (mul_le_of_le_one_right (by positivity) n).trans ?_
  rw [show (Fintype.card (M × (L → Bool))+1:ℝ) = (1+1/Fintype.card (M × (L → Bool))) * Fintype.card (M × (L → Bool)) by
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)],mul_pow]
  exact mul_le_mul_of_nonneg_right ((short_power _ (by positivity) a).trans
    (by linarith only [a])) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! From weighted purity to the variance target. -/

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

set_option exponentiation.threshold 1500000
variable {t d j k l m a : ℕ}

theorem variance_target (big : 6000001 ≤ t) {d u : ℝ} (p : 0 < d)
    (small : d*u ≤ 10000000*(power t 530)⁻¹) :
    u ≤ (power t 300521)⁻¹ * samplingScale (power t 300001) d / 2 := by
  have w : (20000000:ℝ) ≤ power t 10 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 9 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (20000000:ℝ) ≤ 6000001*6000001).trans z
  have k : 2*(10000000*(power t 530)⁻¹) ≤ (power t 520)⁻¹ := by
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),
      one_mul,← power_mul t 10 520]
    exact mul_le_mul_of_nonneg_right (by linarith only [w]) (power_pos big _).le
  have y : (power t 300521)⁻¹ * samplingScale (power t 300001) d = (power t 520)⁻¹ / d := by
    rw [samplingScale,← mul_div_assoc,← power_mul t 520 300001,mul_inv,
      mul_assoc,inv_mul_cancel₀ (power_pos big _).ne',mul_one]
  rw [y,le_div_iff₀ (by norm_num),le_div_iff₀ p]
  linarith only [small,k]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
