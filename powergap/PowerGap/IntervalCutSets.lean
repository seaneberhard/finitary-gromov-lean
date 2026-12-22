/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalEndWeight
public import PowerGap.IntervalFourCap
public import PowerGap.IntervalSlotPairs
public import PowerGap.IntervalSlotQuadruples
public import PowerGap.PilotPrelude

/-! Use the common covariance for the two end factors of a product after partial transpose. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

variable {A B : Rows (I → D) E →L[ℝ] Rows (I → D) E}

theorem flipped_sandwich (v : (I → D) → E) (s t : Finset I) (B : Rows (I → D) E →L[ℝ] Rows (I → D) E)
    (f g : Rows (I → D) E) :
    2*⟪(flippedBlock v t * (B * flippedBlock v s)) f,g⟫ ≤
      (‖B‖ * ‖mat (raw v)‖)*(marginalInputWeight v f + marginalInputWeight v g) := by
  rw [mul_apply_eq_comp,mul_apply_eq_comp,flipped_symmetric (split_cooperates t)]
  have h (x y : Rows (I → D) E) : 2*⟪B x,y⟫ ≤ ‖B‖*(‖x‖^2+‖y‖^2) := by
    have z := (real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
    linarith only [z,mul_nonneg (norm_nonneg B) (sq_nonneg (‖x‖-‖y‖))]
  refine (h _ _).trans ?_
  rw [mul_assoc,mul_add ‖mat (raw v)‖]
  exact mul_le_mul_of_nonneg_left (add_le_add (flipped_weight s v f)
    (flipped_weight t v g)) (norm_nonneg B)

theorem Reverses.weighted (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (h : Reverses A (flippedBlock v t * (B * flippedBlock v s))) :
    ‖A‖ ≤ ‖B‖ * ‖mat (raw v)‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine bilinear_cap _ (by positivity) fun f g => ?_
  conv_lhs => rw [← place_expand b f,← place_expand b g]
  simp only [map_sum,sum_inner,inner_sum,h _ _ _ _,mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    flipped_sandwich v s t B _ _).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  conv_lhs =>
    arg 2
    arg 1
    rw [sum_comm]
  rw [end_weight,end_weight]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (sq_nonneg _) norm) (mul_le_of_le_one_right (sq_nonneg _) norm))
    (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A dimension-free estimate for a product of five disjoint marginals and the sum over singleton marginals. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

set_option maxHeartbeats 800000 in
theorem five_weighted {p q : Finset I} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (h : Disjoint s p) (y : Disjoint t p) (z : Disjoint r p)
    (i : Disjoint s q) (j : Disjoint t q) (k : Disjoint r q) (l : Disjoint p q) :
    ‖block v s * (block v t * (block v r * (block v p * block v q)))‖ ≤
      ‖mat (raw v)‖^4 := by
  have rev := reverse_five v a d c h y z i j k l
  rw [← mul_assoc (flippedBlock v r) (flippedBlock v t),
    ← mul_assoc (flippedBlock v p) (flippedBlock v r * flippedBlock v t)] at rev
  refine (rev.weighted norm).trans ?_
  rw [pow_succ,pow_succ',sq]
  refine mul_le_mul_of_nonneg_right ((norm_mul_le (flippedBlock v p) (flippedBlock v r * flippedBlock v t)).trans (mul_le_mul
    (flipped_cap v p) ?_ (norm_nonneg (flippedBlock v r * flippedBlock v t))
      (norm_nonneg (mat (raw v))))) (norm_nonneg (mat (raw v)))
  exact (norm_mul_le (flippedBlock v r) (flippedBlock v t)).trans (mul_le_mul
    (flipped_cap v r) (flipped_cap v t) (norm_nonneg (flippedBlock v t)) (norm_nonneg (mat (raw v))))

theorem five_single (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^5*‖mat (raw v)‖^4 ≤ δ^5) :
    ‖∑ i, block v {i}‖ ≤ 10^20*1+100*δ := by
  have p := block_family (fun i : I => {i}) norm
  refine paint_sum (A := fun i => block v {i}) (S := fun i => {i}) p
    zero_le_one (by positivity) extra fit (fun i => card_singleton i) (by decide)
    (fun _ a e => paint_single p a e) ?_
  exact fun _ _ _ _ _ => five_weighted norm

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Move a fixed common slot into the distinguished factor before acting in another slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [Fintype I] [Fintype D] in
theorem exchange_pair (i : I) (j : {a // a ≠ i}) (a b : D)
    (x y : {a // a ≠ i} → D) :
    exchange {i,j.val} ((splitAt i D).symm (a,x)) ((splitAt i D).symm (b,y)) =
      (splitAt i D).symm (b,exchange {j} x y) := by
  have right (c : D) (z : {a // a ≠ i} → D) (l : {a // a ≠ i}) :
      (splitAt i D).symm (c,z) l.val = z l :=
    congrFun (congrArg Prod.snd ((splitAt i D).apply_symm_apply (c,z))) l
  have left (c : D) (z : {a // a ≠ i} → D) :
      (splitAt i D).symm (c,z) i = c :=
    congrArg Prod.fst ((splitAt i D).apply_symm_apply (c,z))
  apply (splitAt i D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change exchange _ _ _ i = b
    rw [exchange,ite_eq_left (mem_insert_self _ _),left]
  funext l
  change exchange _ _ _ l.val = exchange {j} x y l
  have q : l.val = j.val ↔ l = j := Subtype.val_inj
  simp only [exchange,mem_insert,mem_singleton,l.property,false_or,q,right]

set_option maxHeartbeats 800000 in
theorem pair_frame (i : I) (b : OrthonormalBasis D ℝ E) (j : {a // a ≠ i})
    (v : (I → D) → E) (f : Rows (I → D) E) (y : {a // a ≠ i} → D) :
    reframe (splitAt i D) b (block v {i,j.val} f).ofLp y =
      block (reframe (splitAt i D) b v) {j} (WithLp.toLp 2
        (reframe (splitAt i D) b f.ofLp)) y := by
  rw [block_apply]
  simp only [reframe,pack_inner]
  unfold pack
  have u (a : D) : block v {i,j.val} f ((splitAt i D).symm (a,y)) =
        ∑ z : {a // a ≠ i} → D, ∑ b : D,
          ⟪v ((splitAt i D).symm (b,z)),f ((splitAt i D).symm (b,exchange {j} y z))⟫ •
            v ((splitAt i D).symm (a,exchange {j} z y)) := by
    rw [block_apply,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
    simp only [exchange_pair]
  simp only [u,sum_tmul,smul_tmul',smul_sum,Finset.sum_smul]
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Transport the sum of the pair operators through the regrouping of a single slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

def pairList (i : I) (v : (I → D) → E) :=
  ∑ j : {a // a ≠ i}, block v {i,j.val}

def pairRows (i : I) (b : OrthonormalBasis D ℝ E) (x : Rows (I → D) E) :=
  WithLp.toLp 2 (reframe (splitAt i D) b x.ofLp)

theorem pairRows_inner (i : I) (b : OrthonormalBasis D ℝ E) (x y : Rows (I → D) E) :
    ⟪x,y⟫ = ⟪pairRows i b x,pairRows i b y⟫ := by
  rw [PiLp.inner_apply (pairRows i b x)]
  exact reframe_pair (splitAt i D) b x y

set_option maxHeartbeats 800000 in
theorem pairRows_action (i : I) (b : OrthonormalBasis D ℝ E)
    (v : (I → D) → E) (x : Rows (I → D) E) :
    pairRows i b (pairList i v x) =
      (∑ j, block (reframe (splitAt i D) b v) {j}) (pairRows i b x) := by
  ext y
  simp only [pairRows,pairList,sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  simp_rw [← pair_frame]
  simp only [reframe,pack,Finset.sum_apply,sum_tmul]
  exact sum_comm

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A norm bound on a sum of positive operators controls the squared norm of its action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem PosFamily.sum_energy (p : PosFamily A θ) (cp : 0 < c)
    (fit : ‖∑ i, A i‖ ≤ c) (x : E) :
    ‖(∑ i, A i) x‖^2 ≤ c*⟪(∑ i, A i) x,x⟫ := by
  let T := ∑ i, A i
  have pos (z : E) : 0 ≤ ⟪T z,z⟫ := by
    simp only [T,sum_apply,sum_inner]
    exact sum_nonneg fun i _ => (p i).2.1 z
  have upper (z : E) : ⟪T z,z⟫ ≤ c*‖z‖^2 := by
    rw [sq,← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((T.le_opNorm z).trans (mul_le_mul_of_nonneg_right fit (norm_nonneg _))) (norm_nonneg _))
  have sym : ⟪T (T x),x⟫ = ⟪T x,T x⟫ := p.symm (T x) x
  have u := pos (c • x - T x)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    sym,real_inner_self_eq_norm_sq] at u
  change ‖T x‖^2 ≤ c*⟪T x,x⟫
  exact le_of_mul_le_mul_left (by linarith only [u,upper (T x)]) cp

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Bound the sum of all the pair marginals involving one fixed position. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

set_option maxHeartbeats 1200000 in
theorem common_bound (i : I) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (cp : 0 ≤ δ) (fit : (Fintype.card I:ℝ)^5*θ^4 ≤ δ^5)
    (x : Rows (I → D) E) :
    ‖pairList i v x‖^2 ≤ (10^20*1+100*δ)*⟪pairList i v x,x⟫ := by
  let w := reframe (splitAt i D) b v
  have small : ∑ z, ‖w z‖^2 ≤ 1 := (reframe_total _ _ _).le.trans norm
  have c : (Fintype.card {a // a ≠ i}:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_subtype_le (fun a : I => a ≠ i))
  have allowance : (Fintype.card {a // a ≠ i}:ℝ)^5*‖mat (raw w)‖^4 ≤ δ^5 :=
    le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) c 5)
      (pow_le_pow_left₀ (norm_nonneg (mat (raw w))) cap 4) (by positivity) (by positivity)) fit
  have high := five_single small cp allowance
  rw [← real_inner_self_eq_norm_sq,pairRows_inner i b,pairRows_inner i b (pairList i v x) x,
    pairRows_action,real_inner_self_eq_norm_sq]
  have p := block_family (fun j : {a // a ≠ i} => {j}) small
  exact p.sum_energy (by positivity) high _

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Identify a sum over pairs containing a given position and count each pair twice. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

def incident (i : I) : Finset (SlotPair I) := univ.filter fun p => i ∈ p.val

theorem incident_eq (v : (I → D) → E) (i : I) :
    pairList i v = ∑ p ∈ incident i, block v p.val := by
  have pair (j : {a // a ≠ i}) : ({i,j.val} : Finset I) ∈ univ.powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j.val,j.property.symm,rfl⟩⟩
  refine sum_bij (fun j _ => ⟨_,pair j⟩) (fun _ _ => mem_filter.mpr
    ⟨mem_univ _,mem_insert_self _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ eq
    have p : ({i,a.val} : Finset I) = {i,b.val} := congrArg Subtype.val eq
    have u := (mem_insert.mp (p ▸ (show a.val ∈ ({i,a.val} : Finset I) by simp) :
      a.val ∈ ({i,b.val} : Finset I))).resolve_left a.property
    exact Subtype.ext (mem_singleton.mp u)
  intro p h
  have hi := (mem_filter.mp h).2
  have c : (p.val.erase i).card = 1 := by
    rw [card_erase_of_mem hi,(mem_powersetCard.mp p.property).2]
  obtain ⟨j,hj⟩ := card_eq_one.mp c
  have ne : j ≠ i := (mem_erase.mp (hj.symm ▸ mem_singleton_self j : j ∈ p.val.erase i)).1
  exact ⟨⟨j,ne⟩,mem_univ _,Subtype.ext (show ({i,j} : Finset I) = p.val by
    rw [← hj,insert_erase hi])⟩

theorem incident_sum (a : SlotPair I → ℝ) : ∑ i, ∑ p ∈ incident i, a p = 2*∑ p, a p := by
  simp only [incident,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,(mem_powersetCard.mp p.property).2,nsmul_eq_mul]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The sum of the squares of the incident sums counts ordered pairs with their intersection multiplicities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem incident_square (v : SlotPair I → E) :
    (∑ p, ∑ q, ((p.val ∩ q.val).card:ℝ)*⟪v p,v q⟫) =
      ∑ i, ‖∑ p ∈ incident i, v p‖^2 := by
  have each (p q : SlotPair I) :
      ((p.val ∩ q.val).card:ℝ)*⟪v p,v q⟫ =
      ∑ i, if i ∈ p.val then if i ∈ q.val then ⟪v p,v q⟫ else 0 else 0 := by
    rw [sum_ite_mem,univ_inter,sum_ite_mem,sum_const,nsmul_eq_mul]
  simp only [each,← real_inner_self_eq_norm_sq]
  simp only [sum_inner]
  simp only [inner_sum]
  simp only [incident,sum_filter]
  conv_lhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm]
  simp only [sum_ite_irrel,sum_const_zero]

theorem incident_cov (p q : SlotPair I) : 625*paintCov p.val q.val =
    4*((p.val ∩ q.val).card:ℝ) + if p = q then 16 else 0 := by
  have a := (mem_powersetCard.mp p.property).2
  have b := (mem_powersetCard.mp q.property).2
  by_cases e : p = q
  · subst q
    simp only [paintCov,paintMean,union_idempotent,inter_self,a,ite_true]
    norm_num
  rw [ite_eq_right e]
  by_cases h : Disjoint p.val q.val
  · rw [paint_zero h,disjoint_iff_inter_eq_empty.mp h]
    simp
  obtain ⟨i,m⟩ := meet_eq_one (a := p) (b := q) (mem_filter.mpr ⟨mem_univ _,h⟩) e
  have c := card_union_add_card_inter p.val q.val
  rw [m,card_singleton,a,b] at c
  rw [paintCov,paintMean,paintMean,paintMean,m,card_singleton,a,b,
    show (p.val ∪ q.val).card = 3 by omega]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Expand the covariance for a pair index as a sum of squared incident sums plus a diagonal term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem pair_covariance (v : SlotPair I → E) :
    625*(∑ p, ∑ q, paintCov p.val q.val*⟪v p,v q⟫) =
      4*(∑ i, ‖∑ p ∈ incident i, v p‖^2) + 16*∑ p, ‖v p‖^2 := by
  rw [← incident_square,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_sum,← mul_assoc,incident_cov,add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (mem_univ p),real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
theorem incident_variance {B : SlotPair I → E →L[ℝ] E} (p : PosFamily B 1)
    (x : E) (one : ‖x‖ = 1) (e : (∑ i, B i) x = δ • x) (dp : 0 ≤ δ) (tp : 1 ≤ θ)
    (cap : ∀ i, ‖∑ a ∈ incident i, B a x‖^2 ≤ θ*∑ a ∈ incident i, ⟪B a x,x⟫) :
    ∑ a, ∑ b, paintCov a.val b.val*⟪B a x,B b x⟫ ≤ θ*δ := by
  have a := sum_le_sum (s := univ) fun i _ => cap i
  rw [← mul_sum,incident_sum,← sum_inner,← sum_apply,e,real_inner_smul_left,
    real_inner_self_eq_norm_sq,one,one_pow,mul_one] at a
  have b := p.energy one e
  have c := pair_covariance (fun a => B a x)
  linarith only [c,a,b,mul_le_mul_of_nonneg_right tp dp,dp]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Control the second purity sum using the covariance identity for pairs and the norm bounds at common positions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

set_option maxHeartbeats 1400000 in
theorem purity_two_incident (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (extra : 0 ≤ δ) (small : (Fintype.card I:ℝ)^5*θ^4 ≤ δ^5)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      10^20*(10^20*1+100*δ)+100*δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 5)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^5 by positivity)
  have q := block_family (fun s : SlotPair I => s.val) norm
  refine (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans
    (paint_sum (I := SlotPair I) (J := I) (S := fun i : SlotPair I => i.val) (h := 2)
      (A := fun s : SlotPair I => block v s.val) (b := 10^20*1+100*δ)
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) le_rfl
      ?_ ?_)
  · intro x a e
    refine incident_variance q x a e (by positivity) (by linarith only [extra]) ?_
    intro i
    have z := common_bound i b norm (cap i) extra small x
    rw [incident_eq,sum_apply,sum_inner] at z
    exact z
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Use the incident covariance bound for the term with two active slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

theorem incident_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 100000*(Fintype.card I:ℝ)^5 ≤ (finrank ℝ E:ℝ)^4*θ₀^5)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₀ : (Fintype.card I:ℝ)^5*(2*θ)^4 ≤ c^5)
    (fit₂ : 100000*((Fintype.card I:ℝ)^2)^5 ≤ (finrank ℝ E:ℝ)^4*c^5)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    {q : ℝ} (fit₄ : 100*(Fintype.card I:ℝ)^6 ≤ (finrank ℝ E:ℝ)*q^2)
    (lo : (Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(10^20*(2*θ₀)+100*θ₀) +
      (2 / (Fintype.card M:ℝ))^2*(10^20*(10^20*1+100*c)+100*c) +
      (2 / (Fintype.card M:ℝ))^3*(7*q) +
      (2 / (Fintype.card M:ℝ))^4*(5*(Fintype.card I:ℝ)^3) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^5) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_one_fifth b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (fifth_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_incident b norm cap cp fit₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  have g := triple_adjusted b norm cap dp flat (by positivity) wp f₀
    (le_trans (by positivity) lo) fit₄ lo mid
  have r := purity_four_estimate b norm dp flat fit₃
  have q := fifth_variance M norm s t g r size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Isolate orders one through five before bounding the geometric tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def sixTailCost (β : ℝ) (k : ℕ) := if 6 ≤ k then β^k else 0

theorem six_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • sixTailCost β k ≤ 2*((n:ℝ)*β)^6 := by
  match n with
  | 0 => simp [sixTailCost]
  | 1 => simp [sixTailCost,sum_range_succ]; positivity
  | 2 => simp [sixTailCost,sum_range_succ]; positivity
  | 3 => simp [sixTailCost,sum_range_succ]; positivity
  | 4 => simp [sixTailCost,sum_range_succ]; positivity
  | m+5 =>
    let n := m+5
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1+1+1) • sixTailCost β (k+1+1+1+1+1+1) ≤ ((n:ℝ)*β)^6*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,sixTailCost,ite_eq_left (by omega),
        ← pow_add,show 6+k = k+1+1+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show sixTailCost β 0 = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1+1) = 0 by simp [sixTailCost],
      show sixTailCost β (0+1+1) = 0 by simp [sixTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem six_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 6 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 4, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 5, f s) +
        2*((Fintype.card I:ℝ)*β)^6 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) +
    (if s.card = 4 then f s else 0) + (if s.card = 5 then f s else 0) + sixTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 6 ≤ s.card
    · simpa [g,sixTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 4 by omega,show s.card ≠ 5 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 by omega) with e | e | e | e | e <;> simp [g,sixTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,sixTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (sixTailCost β),card_univ]
  exact add_le_add le_rfl (six_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Keep the fifth-order contribution to the variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sixth_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c d e : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (four : ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤ d)
    (five : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤ e)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        (2 / (Fintype.card M:ℝ))^4*d + (2 / (Fintype.card M:ℝ))^5*e +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^6 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (six_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) le_rfl)
  · intro s _
    refine (second_piece M v s).trans (mul_le_of_le_one_right (pow_nonneg p _) ?_)
    exact (purity_le _ v).trans ((pow_le_pow_left₀
      (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left first p)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [piece_one,contract_quad]
    exact (oneK_bound M).control _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left second (sq_nonneg β))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left third (pow_nonneg p 3))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left four (pow_nonneg p 4))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

  · refine le_trans ?_ (mul_le_mul_of_nonneg_left five (pow_nonneg p 5))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An order k sum has at most k times the number of ordered strings of length k minus one meeting each summand. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev CutSet (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) := ↥((univ : Finset I).powersetCard (m+1))

def degree_meets (a : CutSet I m) : Finset (CutSet I m) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem degree_meets_sym (a b : CutSet I m) : b ∈ degree_meets a ↔ a ∈ degree_meets b := by
  simp only [degree_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem degree_far_disjoint {a b : CutSet I m} (h : b ∉ degree_meets a) : Disjoint a.val b.val := by
  simpa [degree_meets] using h

theorem slot_degree_count : Fintype.card (CutSet I m) ≤ Fintype.card I ^ (m+1) := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem degree_meets_count (a : CutSet I m) :
    (degree_meets a).card ≤ (m+1)*Fintype.card I^m := by
  let T := fun i : I => ((univ : Finset I).powersetCard m).image (fun s => insert i s)
  have inc : (degree_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = m := by
      simp only [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2,Nat.add_sub_cancel]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^m := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val) => lim i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
