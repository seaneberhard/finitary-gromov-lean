/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctLongerBalancedAdjoint
public import PowerGap.SuccinctLongerFieldSquareRecord
public import PowerGap.SuccinctLongerPrelude

/-! A count in terms of the square of the exceptional dimension and a linear term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {r s : ℝ} {B : E →L[ℝ] E}

theorem square_op_norm (a : ScalarList J K) (p : 0 ≤ r) (h : GoodColumns J K Q A r)
    (h' : GoodColumns J K Q (adjoint A) r) (d : ‖squareRecord J K (forbidden J K Q) A‖ ≤ s) : ‖A‖ ≤ dR E * (s+r) := by
  let P := forbidden J K Q
  have b : 0 ≤ s := (norm_nonneg _).trans d
  have v := add_nonneg b p
  have t (K : Submodule ℝ E) (x : E)
      (u : ‖K.starProjection x‖ ≤ s) (w : ‖Kᗮ.starProjection x‖ ≤ r) : ‖x‖ ≤ s+r := by
    have l := (norm_add_le _ _).trans (add_le_add u w)
    rwa [starProjection_add_starProjection_orthogonal] at l
  have left (i) : ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ P
    exact t P _ ((pi_norm_le_iff_of_nonneg b).mp ((norm_fst_le _).trans d) i)
      (h'.left a p (e i).prop (e.orthonormal.norm_eq_one i))
  have right (i) : ‖A ((stdOrthonormalBasis ℝ Pᗮ) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ Pᗮ
    exact t (fieldLine J K (e i)) _ ((pi_norm_le_iff_of_nonneg b).mp ((norm_snd_le _).trans d) i)
      (h _ (field_free a (e i).prop) (e.orthonormal.norm_eq_one i))
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) v)
  intro z
  have f (S : Submodule ℝ E)
      (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ S) i)‖ ≤ s+r) :
      ‖A (S.starProjection z)‖ ≤ dR S * (s+r) * ‖z‖ := by
    refine (column_image (S.starProjection_apply_mem z) v c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dR_nonneg _) v))
    exact (S.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) S.starProjection_norm_le)
  have k := (norm_add_le _ _).trans (add_le_add (f P left) (f Pᗮ right))
  rw [← map_add,starProjection_add_starProjection_orthogonal,← add_mul,← add_mul,
    dR,dR,← Nat.cast_add,finrank_add_finrank_orthogonal] at k
  exact k

theorem square_separate (a : ScalarList J K) (p : 0 ≤ r)
    (small : 4*dR E*r ≤ 1) (h : GoodColumns J K Q (A-B) (2*r*‖A-B‖) ∧
      GoodColumns J K Q (adjoint (A-B)) (2*r*‖A-B‖))
    (large : 4*dR E*s < ‖A-B‖) :
    s+s ≤ ‖squareRecord J K (forbidden J K Q) A - squareRecord J K (forbidden J K Q) B‖ := by
  rw [← square_record_sub]
  by_contra! e
  have b := square_op_norm a (by positivity) h.1 h.2 e.le
  linarith only [b,large,mul_le_mul_of_nonneg_right small (norm_nonneg (A-B))]

theorem square_count (a : ScalarList J K) {F : Finset (Rot E)} {l : ℕ}
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (e : 0 < s) (fit : 1+s ≤ 2^l*s)
    (near : ∀ U ∈ F, ‖offset U‖ ≤ r)
    (large : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 4*dR E*s < ‖op U - op V‖)
    (pair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
      GoodColumns J K Q (offset (U⁻¹*V)) (r*‖offset (U⁻¹*V)‖)) :
    F.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E)) := by
  let P := forbidden J K Q
  let f := fun U : Rot E => squareRecord J K P (op U)
  have recs (V) (v : V ∈ F) (U) (u : U ∈ F) (ne : V ≠ U) :
      s+s ≤ ‖f V - f U‖ :=
    square_separate a p small ((pair U u V v ne.symm).unbase (near U u) (near V v)) (large V v U u ne)
  refine (ball_count F f e fit (fun U _ => square_record_small _ _ _ U) recs).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  have v : finrank ℝ P ≤ 4*finrank ℝ Q := forbidden_rank J K Q
  exact Nat.mul_le_mul_left _ ((square_record_rank J K P).trans
    (Nat.add_le_add (Nat.pow_le_pow_left v _) le_rfl))

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! Refine a coarser net once at the lower dimension. The bound works even if the original separation already exceeds the coarse radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

theorem square_refine (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r)
    (u : ∀ X ∈ a, separation X U ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply square_count units p small sn fit
  · intro Z z
    obtain ⟨V,v,rfl⟩ := mem_image.mp z
    rw [show f V=U⁻¹*V from rfl,relative_norm]
    exact (op_le_separation V U).trans ((mul_le_mul_of_nonneg_left
      (u _ v) (sqrt_nonneg _)).trans radius)
  · intro X x Y y ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    refine low.trans_lt (lt_of_lt_of_le ?_ (separation_le _ _))
    unfold f
    rw [separation_left]
    exact ap V v W w (fun e => ne (congrArg f e))
  intro X x Y y ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp x
  obtain ⟨W,w,rfl⟩ := mem_image.mp y
  have h : (f V)⁻¹*f W = V⁻¹*W := by unfold f; group
  rw [h]
  apply pair _ v _ w (fun e => ne (congrArg f e))
  rw [two_mul]
  exact (separation_tri V U W).trans (add_le_add (u _ v)
    ((separation_symm _ _).le.trans (u _ w)))

theorem square_net (units : ScalarList J K) (ap : Apart a δ)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 4*dR E*s ≤ δ)
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (radius : √(dR E)*c ≤ r) (cp : 0 ≤ c)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*c →
      GoodColumns J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖)) :
    ∃ b ⊆ a, Apart b (max δ c) ∧
      a.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a cp
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun U u V v ne => max_lt (ap U (n.subset u) V (n.subset v) ne)
    (n.apart U u V v ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ u).1) _ ?_
  intro X _
  apply square_refine (U := X) units (ap.restrict (filter_subset _ _)) sn fit low p small radius
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  intro Y y Z z
  exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! Refine an assigned net at a fixed length. The coarse net only needs to cover, with no assumption of maximum cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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


set_option exponentiation.threshold 2500000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

def squareFee (t w d : ℕ) := t^52*((4*w)^2+4*d)

theorem Design.fine_compare (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^292225)
    (coarse : Net ((relatives S R)^orbitLength t q j) (fixedR t) a)
    (fine : Net ((relatives S R)^orbitLength t q j) (fixedFine t) b) :
    b.card ≤ 2^(squareFee t (finrank ℝ Q) (finrank ℝ E))*a.card := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 900001 := Nat.cast_le.mpr p.dim
  obtain ⟨_,sm,rad⟩ := fixed_columns big (dR_nonneg E) ed
  obtain ⟨fit,low⟩ := fixed_record big (dR_nonneg E) ed
  obtain ⟨f,h⟩ := coarse.assign
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ (fine.subset u)).1) _ ?_
  intro X _
  apply square_refine (U := X) p.units (fine.apart.restrict (filter_subset _ _))
    (inv_pos.mpr (tower_pos _ _)) fit low (inv_nonneg.mpr (tower_pos _ _).le) sm rad
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ (fine.subset v)).2
  intro Y y Z z ne near
  have u := (mem_filter.mp y).1
  have v := (mem_filter.mp z).1
  exact d.pulse_pairs scale p step (fine.subset u) (fine.subset v)
    (fine.apart Y u Z v ne) near

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! A single square-dimensional refinement after the telescoping step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem square_fee (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    squareFee t w d ≤ d*t^(k-1) := by
  have tp : 0 < t := by omega
  have a : t^52*w^2 ≤ d*t^(k-2) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rk 2)).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ rank)
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  have b : d*t^52 ≤ d*t^(k-2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by omega))
  have v : squareFee t w d = 16*(t^52*w^2) + 4*(d*t^52) := by unfold squareFee; ring
  rw [v,show k-1=k-2+1 by omega,pow_succ' t (k-2),mul_left_comm d t]
  exact (show 16*(t^52*w^2)+4*(d*t^52) ≤ 20*(d*t^(k-2)) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem square_step (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    2^(squareFee t w d) * 2^(d*t^(k-1)) ≤ 2^(d*t^k) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.add_le_add_right (square_fee big rk rank room low) _).trans
  rw [← two_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (k-1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! First telescope at one scale. Pay for just one finer record at the selected longer length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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


set_option exponentiation.threshold 2500000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

variable {w k : ℕ}

theorem fixed_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 292333)⁻¹) (step : j ≤ t^292225) :
    adjustedWidth t i h (orbitLength t q j) ≤ fixedR t := by
  have r : tower t 292333 ≤ ((↑(2^(t^817733):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 292333 ≤ 817733)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 39 ≤ 292291))).trans (fixed_floor big _ (by omega)))


omit [DecidableEq (Rot E)] in
theorem window_volume (big : 6000001 ≤ t) {k m : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (charge : e+55 ≤ k+m)
    (h : Apart b (fixedR t)) : b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  classical
  have w := unit_family_cost (univ : Finset b) (fun Y => op Y.val)
    (fun _ _ => norm_op _) (t^39)
  rw [BGT.Walks.end_dim] at w
  have a : (univ : Finset b).card ≤ 2^((t^39+3)*(finrank ℝ E)^2) := by
    refine le_trans (card_le_cost ?_) w
    intro X _ Y _ ne
    exact (fixed_floor big (t^32) (by omega)).trans_lt
      ((h _ X.property _ Y.property (fun z => ne (Subtype.ext z))).trans_le
        (separation_le _ _))
  rw [card_univ,Fintype.card_coe] at a
  refine a.trans (Nat.pow_le_pow_right (by decide) ?_)
  have tp : 0 < t := by omega
  have p : t^39+3 ≤ t^40 := by
    have g := Nat.le_self_pow (by decide : (39:ℕ) ≠ 0) t
    have j := Nat.mul_le_mul_right (t^39) (show 2 ≤ t by omega)
    rw [pow_succ' t 39]
    omega
  rw [sq,Nat.mul_left_comm, Nat.mul_assoc (finrank ℝ E),← pow_add]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul p size).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

omit [DecidableEq (Rot E)] in
theorem local_window_cap (big : 6000001 ≤ t) {k m v : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (low : t^e ≤ finrank ℝ E)
    (charge : min (2*e+55) (v+1) ≤ e+k+m)
    (h : Apart b (fixedR t)) (cap : b.card ≤ 2^(t^v)) :
    b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  rw [min_le_iff] at charge
  rcases charge with a|a
  · exact window_volume big size (by omega) h
  refine cap.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem Design.fixed_window (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) (1978227+1) ≤ e+k+w)
    (square : 2*(splitSize t (finrank ℝ E))+54 ≤ e+k) (low : 54 ≤ k) (_ww : w ≤ 292225)
    (z : ℕ) (room : z+t^w ≤ t^292225) :
    ∃ j, z ≤ j ∧ j < z+t^w ∧ ∃ a c : Finset (Rot E),
      Net ((relatives S R)^orbitLength t q j) (fixedR t) a ∧
      Net ((relatives S R)^(32*orbitLength t q j)) (fixedFine t) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  have u (j : ℕ) := rot_net ((relatives S R)^orbitLength t q j)
    (show 0 ≤ fixedR t from (dyadic_pos _ _).le)
  choose f hf using u
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost : (f (z+t^w)).card ≤ 2^(finrank ℝ E*t^(k-1)*t^w) := by
    refine local_window_cap (v:=1978227) big scale.upto scale.lower fee (hf _).apart ?_
    refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
    intro U x V y uv
    exact (fixed_margin big p.index p.stage d.error room).trans_lt
      (((hf _).apart U x V y uv).trans_le (separation_le U V))
  obtain ⟨m,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^w) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  obtain ⟨b,net⟩ := rot_net ((relatives S R)^orbitLength t q (z+m+1))
    (show 0 ≤ fixedFine t from (dyadic_pos _ _).le)
  refine ⟨z+m,by omega,by omega,f (z+m),b,hf _,by rw [← orbit_succ]; exact net,?_⟩
  rw [← add_assoc] at c
  refine (d.fine_compare scale p (by omega) (hf _) net).trans ?_
  apply (Nat.mul_le_mul_left _ c).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (square_step big d.rank scale.lower (by omega) low)

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! The terminal ascent uses one unfiltered covering of an almost fixed subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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


set_option exponentiation.threshold 2500000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

open TensorProduct
variable {W : Rot E} {H : Submodule ℝ (E ⊗[ℝ] E)}

theorem fixed_fit (big : 6000001 ≤ t) :
    1+fixedR t/8 ≤ 2^(t^40)*(fixedR t/8) := by
  have m : 9*tower t 39 ≤ tower t 40 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 39 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 40 * fixedR t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_floor big _ (show t^32 ≤ t^32+1 by omega)) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : fixedR t ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

theorem fixed_rank_bound {d : ℕ} (big : 6000001 ≤ t) (scale : BlockScale t d e) :
    t^40*(8*t^(2*e+2-powerLength t d)) ≤ d*t^815757 := by
  have g := projected_band big scale.hi scale.lower
  rw [Nat.mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega :
      40+(2*e+2-powerLength t (d))+1 ≤ e+815757))
      ((pow_add t e 815757).le.trans (Nat.mul_le_mul_right _ scale.lower))))

omit [DecidableEq (Rot E)] in
theorem orbit_bound {r δ : ℝ} {l L : ℕ} [Nontrivial E]
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2) (lp : 0 < L)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*((L:ℝ)*δ) ≤ r)
    (h : Apart a r) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ δ) :
    a.card ≤ 2^(l*finrank ℝ H) := by
  refine almost_fixed_count (f := fun V => point (U⁻¹ * V))
    (P := H) (adAverage_bound W L) cut p fit room
    (fun V _ => (point_unit (U⁻¹*V)).le) ?_ ?_
  · intro V hv
    exact ad_motion lp ((turn_relative U V W).le.trans (v V hv))
  · intro V hv Z hz ne
    change r < separation (U⁻¹*V) (U⁻¹*Z)
    rw [separation_left]
    exact h V hv Z hz ne

omit [DecidableEq (Rot E)] in
theorem SparseAd.fixed_cell [Nontrivial E] (big : 6000001 ≤ t) (w : SparseAd t e W H)
    (scale : BlockScale t (finrank ℝ E) e)
    (h : Apart a (fixedR t)) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ fixedS t) :
    a.card ≤ 2^(finrank ℝ E*t^815757) := by
  exact (orbit_bound w.2.2 (pow_pos (by omega : 0 < t) _) (show 0 < fixedR t from dyadic_pos _ _) (fixed_fit big)
    (inter_room big (t^32) (finrank ℝ E)) h U v).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ w.2.1).trans (fixed_rank_bound big scale)))

theorem SparseAd.fixed_orbit [Nontrivial E] (big : 6000001 ≤ t)
    (scale : BlockScale t (finrank ℝ E) e) (apart : Apart a (fixedR t)) (main : SparseAd t e W H)
    (net : Net (a.image (turn W)) (fixedS t) b) :
    a.card ≤ 2^(finrank ℝ E*t^815757)*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply main.fixed_cell big scale (apart.restrict (filter_subset _ _)) U
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! A separated family of words and a net at a longer word length and finer resolution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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

set_option exponentiation.threshold 2500000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

omit [FiniteDimensional ℝ E] in
theorem turn_word (sym : D⁻¹ = D) (w : W ∈ D^m) (u : U ∈ D^n) :
    turn W U ∈ D^(n+m+n) := by
  rw [turn,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul u w) (word_inv sym u)

structure LargeOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^292225
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (fixedS t)
  net : Net (D^(32*orbitLength t q j)) (fixedFine t) c
  nonempty : 1 ∈ D → b.Nonempty

theorem length_mono (t q : ℕ) {z j : ℕ} (le : z ≤ j) :
    orbitLength t q z ≤ orbitLength t q j := by
  unfold orbitLength
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 292224 ≤ r)
    (room : z+t^r ≤ t^292225) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^815757))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have ww : r ≤ 292225 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room)
  have el := scale.lo
  have eh := scale.hi
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 815757) (by omega) (by rw [scale.split_eq]; unfold Rotations.Succinct.Longer.splitAt; split <;> omega) (by decide) ww z room
  have r' := length_mono t q zj
  have l := jw.trans_le room
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y := u.fixed_orbit big scale g.apart n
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
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! Cyclically exchange compressions and ambient operators, keeping the change of trace normalization explicit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

def plane (L : F →ₗᵢ[ℝ] E) :=
  L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap)

def restrictOp (L : F →ₗᵢ[ℝ] E) (V : Rot E) :=
  (adjoint L.toContinuousLinearMap).comp ((op V).comp L.toContinuousLinearMap)

def partTrace (L : F →ₗᵢ[ℝ] E) (V : Rot E) := tau (restrictOp L V)

theorem realTr_rect (A : F →L[ℝ] E) (B : E →L[ℝ] F) :
    realTr (A.comp B) = realTr (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem plane_small : ‖plane L‖ ≤ 1 := by
  rw [plane]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    L.norm_toContinuousLinearMap_le

theorem plane_adj : adjoint (plane L) = plane L := by
  rw [plane,adjoint_comp,adjoint_adjoint]

theorem plane_trace : realTr (plane L) = dR F := by
  rw [plane,realTr_rect,LinearIsometry.adjoint_comp_self,realTr_one]

theorem restrictOp_small (V : Rot E) : ‖restrictOp L V‖ ≤ 1 := by
  rw [restrictOp]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    ((opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op V)).trans L.norm_toContinuousLinearMap_le))

theorem restrictOp_inner (V : Rot E) (x y : F) :
    ⟪restrictOp L V x,y⟫ = ⟪V (L x),L y⟫ := by
  rw [restrictOp,comp_apply,adjoint_inner_left]
  rfl

theorem partTrace_bound (V : Rot E) : |partTrace L V| ≤ 1 :=
  (tau_bound _).trans (restrictOp_small L V)

theorem plane_product (V : Rot E) :
    realTr (op V * plane L) = realTr (restrictOp L V) := by
  change realTr ((op V).comp (L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap))) = _
  rw [← comp_assoc,realTr_rect]; rfl

theorem plane_spin (V U : Rot E) :
    realTr (op V*spun (plane L) U) = realTr (restrictOp L (turn V U⁻¹)) := by
  rw [spun,adj_op_inv,← mul_assoc,realTr_comm _ (op U⁻¹),← mul_assoc,← map_mul op,
    ← mul_assoc,← map_mul op,plane_product,turn,inv_inv]

theorem scaled_part [Nontrivial F] (V U : Rot E) :
    tau (op V*spun (plane L) U) = dR F*(dR E)⁻¹ * partTrace L (turn V U⁻¹) := by
  rw [tau_eq,plane_spin,partTrace,tau_eq]
  have p : 0 < dR F := dR_pos
  field_simp

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! Conjugating by the same short law transfers the average trace bias to an arbitrary weak input block of sufficient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 2500000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem plane_loss (big : 6000001 ≤ t) {d r : ℝ} (d₀ : power t 293598 ≤ d)
    (r₀ : r ≤ power t 232900) :
    64*(r+1) ≤ d*(invPower t 6425/4) := by
  have g : 512*power t 232900*power t 6425 ≤ d := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by decide) (by norm_num)).trans d₀
  rw [invPower,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 4),← div_eq_mul_inv,
    le_div_iff₀ (power_pos big _)]
  linarith only [g,mul_le_mul_of_nonneg_right r₀ (power_pos big 6425).le,
    mul_le_mul_of_nonneg_right (power_one big 232900) (power_pos big 6425).le]

theorem mean_part [Nontrivial E] [Nontrivial F] (a : Law E)
    (w : |a.mean (fun U => tau (op V*spun (plane L) U)) -
      tau (op V) * tau (plane L)| ≤ 64*(dR Q+1)*(dR E)⁻¹)
    (error : 64*(dR Q+1) ≤ dR F*(ε/4)) (v : ε ≤ tau (op V)) :
    3*ε/4 ≤ a.mean (fun U => partTrace L (turn V U⁻¹)) := by
  simp only [scaled_part L] at w
  rw [expect_scale,tau_eq (plane L),plane_trace] at w
  have p : 0 < dR F*(dR E)⁻¹ := mul_pos dR_pos (inv_pos.mpr dR_pos)
  apply le_of_mul_le_mul_left _ p
  linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left v p.le,
    mul_le_mul_of_nonneg_right error (inv_pos.mpr (dR_pos (E := E))).le]

variable [DecidableEq (Rot E)]

/-- Independent input for the supplementary Gaussian proof. -/
structure PlaneTest (law : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (t q : ℕ) : Prop where
  nontrivial : Nontrivial E
  rank : finrank ℝ Q ≤ t^232900
  one : 1 ∈ D
  short : ∀ x ∈ law.atoms, x.2 ∈ D^(2*q)
  linear : ∀ {Z B : E →L[ℝ] E}, ‖Z‖ ≤ 1 → adjoint Z = Z → ‖B‖ ≤ 1 →
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹

omit [Finite I] in
theorem PlaneTest.part (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : invPower t 6425 ≤ tau (op V)) :
    3*invPower t 6425/4 ≤ law.mean (fun U => partTrace L (turn V U⁻¹)) := by
  let := d.nontrivial
  let : Nontrivial F := finrank_pos_iff.mp
    ((pow_pos (by omega : 0 < t) _).trans_le dim)
  have a : power t 293598 ≤ dR F := by unfold dR power; exact_mod_cast dim
  have b : dR Q ≤ power t 232900 := Nat.cast_le.mpr d.rank
  exact mean_part L law (d.linear (plane_small L) (plane_adj L) (norm_op V))
    (plane_loss big a b) v

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! One atom works for a sizeable proportion of a fixed family. This step uses a first moment only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem atom_high {f : Rot E → ℝ} (h : ε ≤ law.mean f) :
    ∃ u ∈ law.atoms, ε ≤ f u.2 := by
  have a : law.mean (fun U => -1*f U) ≤ -ε := by
    rw [expect_scale]; linarith
  obtain ⟨u,v,w⟩ := atom_witness a
  exact ⟨u,v,by linarith⟩

theorem many_above {D : Type} {s : Finset D} {f : D → ℝ}
    (u : ∀ i ∈ s, f i ≤ 1) (p : 0 ≤ δ)
    (a : (s.card:ℝ)*ε ≤ ∑ i ∈ s, f i) :
    ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i := by
  classical
  refine ⟨s.filter (fun i => δ ≤ f i),filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h : ∑ i ∈ s, f i ≤ ∑ i ∈ s, ((if δ ≤ f i then (1:ℝ) else 0) + δ) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith only [p,u i hi]
    next lo => exact (le_of_not_ge lo).trans (by rw [zero_add])
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul] at h
  linarith only [a,h]

omit [FiniteDimensional ℝ E] in
theorem many_means {D : Type} {s : Finset D} {f : D → Rot E → ℝ}
    (p : 0 ≤ δ) (u : ∀ i ∈ s, ∀ V, f i V ≤ 1)
    (a : ∀ i ∈ s, ε ≤ law.mean (f i)) :
    ∃ x ∈ law.atoms, ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i x.2 := by
  have e : (s.card:ℝ)*ε ≤ law.mean (fun V => ∑ i ∈ s, f i V) := by
    rw [expect_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum a
  obtain ⟨x,v,h⟩ := atom_high e
  exact ⟨x,v,many_above (fun i hi => u i hi x.2) p h⟩

variable [DecidableEq (Rot E)]

omit [Finite I] in
theorem PlaneTest.many_parts (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : ∀ V ∈ a, invPower t 6425 ≤ tau (op V)) :
    ∃ U ∈ (relatives s₀ R)^(2*q), ∃ b ⊆ a, (a.card:ℝ)*(invPower t 6425/4) ≤ b.card ∧
      ∀ V ∈ b, invPower t 6425/2 ≤ partTrace L (turn V U⁻¹) := by
  have n := invPower_pos big 6425
  obtain ⟨x,u,b,sub,c,e⟩ := many_means (s := a) (f := fun V U => partTrace L (turn V U⁻¹))
    (law := law) (show 0 ≤ invPower t 6425/2 by positivity)
    (fun _ _ _ => (le_abs_self _).trans (partTrace_bound _ _))
    (fun V hv => d.part L big dim (v V hv))
  rw [show 3*invPower t 6425/4-invPower t 6425/2 = invPower t 6425/4 by ring] at c
  exact ⟨x.2,d.short _ u,b,sub,c,e⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end

/-! A large family of words with high normalized trace on a prescribed weak block, with its final net and a common length budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Longer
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem retain_loss (big : 6000001 ≤ t) {m n : ℕ}
    (le : (m:ℝ)*(invPower t 6425/4) ≤ n) : m ≤ 2^(t^535060)*n := by
  have p := power_pos big 6425
  rw [invPower,← mul_div_assoc,← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ p] at le
  have a : 4*power t 6425 ≤ tower t 535060 := by
    exact (power_gain big (by decide : 6425 < 6426) (by norm_num : (4:ℝ) ≤ 6000001)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  have b : (m:ℝ) ≤ tower t 535060*n := by
    linarith only [le,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)]
  unfold tower at b
  exact_mod_cast b

/-- A stronger bias and a smaller covering loss for the supplementary
Gaussian argument. These are separate hypotheses. -/
structure RichOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (intermediate t j)
  trace : ∀ V ∈ b, invPower t 6425 ≤ tau (op V)
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(2*t^535060)*b.card

structure PartOrbit (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E)) (t q j : ℕ)
    (a c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : a ⊆ D^(8*orbitLength t q j)
  apart : Apart a (intermediate t j)
  trace : ∀ V ∈ a, invPower t 6425/2 ≤ partTrace L V
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(3*t^535060)*a.card

omit [Finite I] in
theorem PlaneTest.part_orbit (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (extra : ∃ j b c, RichOrbit (relatives s₀ R) t q j b c)
    (dim : t^293598 ≤ finrank ℝ F) : ∃ j a c, PartOrbit L (relatives s₀ R) t q j a c := by
  obtain ⟨j,b,c,e⟩ := extra
  obtain ⟨U,u,a,sub,y,v⟩ := d.many_parts L big dim e.trace
  let f := fun V => turn V U⁻¹
  have h₀ : ∀ V ∈ a, ∀ W ∈ a, V ≠ W → intermediate t j < separation (f V) (f W) := by
    intro V z W w ne
    unfold f
    rw [separation_turn]
    exact e.apart V (sub z) W (sub w) ne
  refine ⟨j,a.image f,c,e.step,?_,Apart.image h₀,?_,e.net,?_⟩
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    have amp : q ≤ orbitLength t q j := by
      have g := orbit_poly big q j 0 (by decide)
      rw [pow_zero,one_mul] at g
      omega
    have sym := relatives_inv s₀ R
    have k := turn_word sym (e.words (sub z)) (word_inv sym u)
    exact pow_subset_pow_right (d.one) (by omega) k
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    exact v V z
  rw [Apart.card_image (dyadic_pos _ _).le h₀,show 3*t^535060 = 2*t^535060+t^535060 by omega,
    pow_add,mul_assoc]
  exact e.cost.trans (Nat.mul_le_mul_left _ (retain_loss big y))

theorem PartOrbit.nonempty {L : F →ₗᵢ[ℝ] E} (h : PartOrbit L D t q j a c) (one : 1 ∈ D) :
    a.Nonempty := by
  have d := card_pos.mpr (h.net.nonempty ⟨1,one_mem_pow one⟩)
  by_contra z
  have e := h.cost
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,mul_zero] at e
  exact d.not_ge e

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Longer
end
