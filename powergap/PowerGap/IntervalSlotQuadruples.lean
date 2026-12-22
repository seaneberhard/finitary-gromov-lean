/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalFourCap
public import PowerGap.IntervalPaintEnergy
public import PowerGap.IntervalSlotPairs
public import PowerGap.PilotPrelude

/-! Transpose the shared output in a product supported on five disjoint sets of inputs. -/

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

set_option maxHeartbeats 3000000 in
theorem reverse_five {p q : Finset I} (v : (I → D) → E) (a : Disjoint s t)
    (b : Disjoint s r) (c : Disjoint t r) (d : Disjoint s p) (e : Disjoint t p)
    (f : Disjoint r p) (g : Disjoint s q) (h : Disjoint t q)
    (i' : Disjoint r q) (j' : Disjoint p q) :
    Reverses (block v s * (block v t * (block v r * (block v p * block v q))))
      (flippedBlock v q * (flippedBlock v p * (flippedBlock v r * (flippedBlock v t * flippedBlock v s)))) := by
  intro X Y u w
  simp only [PiLp.inner_apply,mul_apply_eq_comp,block_apply,flippedBlock_apply,
    inner_sum,sum_inner,place_apply,real_inner_smul_left,real_inner_smul_right,Finset.sum_smul,
    exchange_outside a,exchange_outside a.symm,exchange_outside b,exchange_outside b.symm,
    exchange_outside c,exchange_outside c.symm,exchange_outside d,exchange_outside d.symm,
    exchange_outside e,exchange_outside e.symm,exchange_outside f,exchange_outside f.symm,
    exchange_outside g,exchange_outside g.symm,exchange_outside h,exchange_outside h.symm,
    exchange_outside i',exchange_outside i'.symm,exchange_outside j',exchange_outside j'.symm,
    exchange_comm g,exchange_comm h,exchange_comm i',exchange_comm j',
    exchange_comm a,exchange_comm b,exchange_comm c,exchange_comm d,exchange_comm e,exchange_comm f]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
    arg 2; ext k
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [real_inner_comm (v i) (v (exchange t j x)),real_inner_comm (v j) (v (exchange r k x)),
    real_inner_comm (v k) (v (exchange p l x)),real_inner_comm (v l) (v (exchange q m x))]
  ring

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The dimension factor from partial transpose is paid once for the five disjoint blocks. -/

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

theorem five_cap {p q : Finset I} (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (h : Disjoint s p) (y : Disjoint t p) (z : Disjoint r p)
    (i : Disjoint s q) (j : Disjoint t q) (k : Disjoint r q) (l : Disjoint p q) :
    ‖block v s * (block v t * (block v r * (block v p * block v q)))‖ ≤
      (finrank ℝ E : ℝ)*‖mat (raw v)‖^5 := by
  refine ((reverse_five v a d c h y z i j k l).bound b).trans ?_
  rw [finrank_eq_card_basis b.toBasis]
  have link (u : Finset I) {T : Rows (I → D) E →L[ℝ] Rows (I → D) E} {k : ℕ}
      (h : ‖T‖ ≤ ‖mat (raw v)‖^k) :
      ‖flippedBlock v u * T‖ ≤ ‖mat (raw v)‖^(k+1) := by
    rw [pow_succ']
    exact (norm_mul_le _ T).trans
      (mul_le_mul (flipped_cap v u) h (norm_nonneg T) (norm_nonneg _))
  have first : ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖^1 := by
    rw [pow_one]
    exact flipped_cap _ _
  exact mul_le_mul_of_nonneg_left (link q (link p (link r (link t first)))) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Control the contribution of four disjoint partial sums by the common estimate for distinct indices. -/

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

omit [FiniteDimensional ℝ E] in
theorem disjoint_quartets {a b d e : Finset I} (pd : 0 ≤ δ)
    (ab : Disjoint a b) (ad : Disjoint a d) (bd : Disjoint b d)
    (ae : Disjoint a e) (be : Disjoint b e) (de : Disjoint d e)
    (distinct : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ‖A i * (A j * (A k * A l))‖ ≤ δ) :
    ‖(∑ i ∈ a, A i) * ((∑ j ∈ b, A j) * ((∑ k ∈ d, A k) * ∑ l ∈ e, A l))‖ ≤
      (Fintype.card I:ℝ)^4*δ := by
  classical
  have ne {u z : Finset I} {i j : I} (p : Disjoint u z) (h : i ∈ u) (g : j ∈ z) :
      i ≠ j := fun eq => disjoint_left.mp p h (eq.symm ▸ g)
  simp only [sum_mul,mul_sum]
  refine le_trans ?_ (show (∑ _l ∈ e, ∑ _k ∈ d, ∑ _j ∈ b, ∑ _i ∈ a, δ) ≤
      (Fintype.card I:ℝ)^4*δ from ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => distinct i j k l
      (ne ab hi hj) (ne ad hi hk) (ne bd hj hk) (ne ae hi hl) (ne be hj hl) (ne de hk hl))
  simp only [sum_const,nsmul_eq_mul]
  rw [show (Fintype.card I:ℝ)^4*δ = (Fintype.card I:ℝ)*(Fintype.card I*
    (Fintype.card I*(Fintype.card I*δ))) by ring]
  gcongr <;> exact card_le_univ _

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A fourth power estimate by splitting the summands, with no expansion of the repeated-index terms. -/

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

theorem quartic_sum_bound (p : PosFamily A θ)
    (tt : 0 ≤ θ) (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^4*δ ≤ c^4)
    (distinct : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ‖A i * (A j * (A k * A l))‖ ≤ δ) :
    ‖∑ i, A i‖ ≤ 10^8*θ+10*c := by
  classical
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  let q := ‖∑ i, A i‖
  have qp : 0 ≤ q := norm_nonneg _
  have energy : ∑ i, ‖A i x‖^2 ≤ (q/10000)^2 := by
    refine (p.energy one e).trans ?_
    change 10^8*θ+10*c < q at h
    change θ*q ≤ _
    linarith only [mul_le_mul_of_nonneg_right h.le qp,mul_nonneg extra qp]
  have sum : ∑ i, A i x = q • x := by rw [← sum_apply]; exact e
  obtain ⟨a,b,d,s,ab,ad,bd,as',bs,ds,u,v,w,z⟩ := quarter_action (fun i => A i x)
    (by positivity : 0 ≤ q/10000) energy sum
  rw [← sum_apply] at u v w z
  have l := quarter_product qp one (p.portion a) (p.portion b) (p.portion d) u v w z
  have g := (disjoint_quartets pd ab ad bd as' bs ds distinct).trans fit
  have s : 10*c < q := lt_of_le_of_lt (by linarith only [tt] : 10*c ≤ 10^8*θ+10*c) h
  linarith only [l,g,pow_lt_pow_left₀ s (by positivity) (by decide : (4:ℕ) ≠ 0),pow_nonneg extra 4]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Pay one output dimension on four distinct input slots in the total purity bound. -/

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

theorem quartic_room {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 10000*j^4 ≤ d^3*c^4) :
    j^4*(d*n^4) ≤ c^4 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 3)
  calc
    d^3*(j^4*(d*n^4)) = (d*n)^4*j^4 := by ring
    _ ≤ 10^4*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 4) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem purity_one_quartic (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^4) ≤ δ^4) :
    ∑ i, purity (splitAt i D) v ≤ 10^8*θ+10*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (quartic_sum_bound (one_family b cap) tt (by positivity) extra fit ?_)
  exact fun _ _ _ _ a d c h y z => four_cap b v (disjoint_singleton.mpr a)
    (disjoint_singleton.mpr d) (disjoint_singleton.mpr c)
    (disjoint_singleton.mpr h) (disjoint_singleton.mpr y) (disjoint_singleton.mpr z)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A bound on the sum of positive operators with separate estimates for coincident, meeting and disjoint indices. -/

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

variable [DecidableEq I]

theorem neighbor_bound (p : PosFamily A 1) (N : I → Finset I) {r : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^2*δ ≤ c^2) (tp : 0 ≤ θ)
    (near : ∀ i j, j ∈ N i → i ≠ j → ∀ x,
      2*⟪A i x,A j x⟫ ≤ θ*(⟪A i x,x⟫+⟪A j x,x⟫))
    (far : ∀ i j, j ∉ N i → ∀ x, ‖x‖ = 1 → ⟪A i x,A j x⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ 1+θ*r+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have z := partial_overlap N card sym (fun i => ⟪A i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => ⟪A i x,A j x⟫) pd tp
    (fun i => by rw [real_inner_self_eq_norm_sq]; simpa only [one_mul] using (p i).2.2 x)
    (fun i j y n => near i j y n x) (fun i j y => far i j y x one)
  have eq : ∑ i, ∑ j, ⟪A i x,A j x⟫ = ‖∑ i, A i‖^2 := by
    simp only [← inner_sum,← sum_inner,← sum_apply]
    rw [e,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [eq,← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one] at z
  have qc := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h
  have f := mul_lt_mul_of_pos_right h (extra.trans_lt qc)
  have g := mul_le_mul_of_nonneg_left qc.le extra
  linarith only [z,fit,f,g]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Summing two-slot purities using the one-slot norm bound. -/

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

theorem purity_two_sharp (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      1+w*(2*(Fintype.card I:ℝ))+δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := neighbor_bound (block_family (fun s : SlotPair I => s.val) norm)
    meets meets_count meets_sym (by positivity) extra (h.trans fit) p
    (meet_cap b norm cap tp p u)
    (fun _ _ a => pair_cap b v (far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans q

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Control the first two sums of purities by the same five-color estimate. -/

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

theorem fifth_room {j d n c : ℝ} (jp : 0 ≤ j) (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100000*j^5 ≤ d^4*c^5) :
    j^5*(d*n^5) ≤ c^5 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 4)
  calc
    d^4*(j^5*(d*n^5)) = (d*n)^5*j^5 := by ring
    _ ≤ 10^5*j^5 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 5) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem purity_one_fifth (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ i, purity (splitAt i D) v ≤ 10^20*θ+100*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (paint_sum (S := fun i => {i}) (one_family b cap) tt (by positivity) extra fit
      (fun i => card_singleton i) (by decide)
      (fun _ a e => paint_single (one_family b cap) a e) ?_)
  exact fun _ _ _ _ _ => five_cap b v

set_option maxHeartbeats 1400000 in
theorem purity_two_fifth (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      10^20*(1+w*(2*(Fintype.card I:ℝ)))+100*δ := by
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
      (A := fun s : SlotPair I => block v s.val) (b := 1+w*(2*(Fintype.card I:ℝ)))
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) le_rfl
      (fun _ a e => paint_pairs (J := I) (B := fun s : SlotPair I => block v s.val) q a e p (meet_cap b norm cap tp p u)) ?_)
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Separate three orders in the variance. The unrestricted geometric tail begins in degree four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def fourTailCost (β : ℝ) (k : ℕ) := if 4 ≤ k then β^k else 0

theorem four_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • fourTailCost β k ≤ 2*((n:ℝ)*β)^4 := by
  match n with
  | 0 => simp [fourTailCost]
  | 1 => simp [fourTailCost,sum_range_succ]; positivity
  | 2 => simp [fourTailCost,sum_range_succ]; positivity
  | m+3 =>
    let n := m+3
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1) • fourTailCost β (k+1+1+1+1) ≤ ((n:ℝ)*β)^4*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,fourTailCost,ite_eq_left (by omega),
        ← pow_add,show 4+k = k+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show fourTailCost β 0 = 0 by simp [fourTailCost],
      show fourTailCost β (0+1) = 0 by simp [fourTailCost],
      show fourTailCost β (0+1+1+1) = 0 by simp [fourTailCost],
      show fourTailCost β (0+1+1) = 0 by simp [fourTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem four_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 4 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
        2*((Fintype.card I:ℝ)*β)^4 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) + fourTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 4 ≤ s.card
    · simpa [g,fourTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with e | e | e <;> simp [g,fourTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,fourTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (fourTailCost β),card_univ]
  exact add_le_add le_rfl (four_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Keep the four lowest orders and sum the geometric remainder starting at five. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def fiveTailCost (β : ℝ) (k : ℕ) := if 5 ≤ k then β^k else 0

theorem five_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • fiveTailCost β k ≤ 2*((n:ℝ)*β)^5 := by
  match n with
  | 0 => simp [fiveTailCost]
  | 1 => simp [fiveTailCost,sum_range_succ]; positivity
  | 2 => simp [fiveTailCost,sum_range_succ]; positivity
  | 3 => simp [fiveTailCost,sum_range_succ]; positivity
  | m+4 =>
    let n := m+4
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1+1) • fiveTailCost β (k+1+1+1+1+1) ≤ ((n:ℝ)*β)^5*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,fiveTailCost,ite_eq_left (by omega),
        ← pow_add,show 5+k = k+1+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show fiveTailCost β 0 = 0 by simp [fiveTailCost],
      show fiveTailCost β (0+1) = 0 by simp [fiveTailCost],
      show fiveTailCost β (0+1+1+1+1) = 0 by simp [fiveTailCost],
      show fiveTailCost β (0+1+1+1) = 0 by simp [fiveTailCost],
      show fiveTailCost β (0+1+1) = 0 by simp [fiveTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem five_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 5 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 4, f s) +
        2*((Fintype.card I:ℝ)*β)^5 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) +
    (if s.card = 4 then f s else 0) + fiveTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 5 ≤ s.card
    · simpa [g,fiveTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 4 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by omega) with e | e | e | e <;> simp [g,fiveTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,fiveTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (fiveTailCost β),card_univ]
  exact add_le_add le_rfl (five_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Three separate low-order estimates followed by the geometric tail. -/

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

theorem quartic_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^4 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (four_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl)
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

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Variance after independent signed samples using the first four sums of purities. -/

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

theorem fifth_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c d : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (four : ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤ d)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        (2 / (Fintype.card M:ℝ))^4*d + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^5 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (five_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) le_rfl)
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

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! At most three times the square of the order triples meet a fixed triple. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotTriple (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 3)

def triple_meets (a : SlotTriple I) : Finset (SlotTriple I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem triple_meets_sym (a b : SlotTriple I) : b ∈ triple_meets a ↔ a ∈ triple_meets b := by
  simp only [triple_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem triple_far_disjoint {a b : SlotTriple I} (h : b ∉ triple_meets a) : Disjoint a.val b.val := by
  simpa [triple_meets] using h

theorem slot_triple_count : Fintype.card (SlotTriple I) ≤ Fintype.card I ^ 3 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem triple_meets_count (a : SlotTriple I) :
    (triple_meets a).card ≤ 3*Fintype.card I^2 := by
  let T := fun i : I => ((univ : Finset I).powersetCard 2).image (fun s => insert i s)
  have inc : (triple_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = 2 := by
      rw [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^2 := by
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

/-! A four-element set meets at most four times the cube of the number of available slots other four-element sets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotQuadruple (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 4)

def quadruple_meets (a : SlotQuadruple I) : Finset (SlotQuadruple I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem quadruple_meets_sym (a b : SlotQuadruple I) : b ∈ quadruple_meets a ↔ a ∈ quadruple_meets b := by
  simp only [quadruple_meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem quadruple_far_disjoint {a b : SlotQuadruple I} (h : b ∉ quadruple_meets a) : Disjoint a.val b.val := by
  simpa [quadruple_meets] using h

theorem slot_quadruple_count : Fintype.card (SlotQuadruple I) ≤ Fintype.card I ^ 4 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem quadruple_meets_count (a : SlotQuadruple I) :
    (quadruple_meets a).card ≤ 4*Fintype.card I^3 := by
  let T := fun i : I => ((univ : Finset I).powersetCard 3).image (fun s => insert i s)
  have inc : (quadruple_meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    have h : (b.val.erase i).card = 3 := by
      rw [card_erase_of_mem ib,(mem_powersetCard.mp b.property).2]
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨_,mem_powersetCard.mpr
      ⟨subset_univ _,h⟩,insert_erase ib⟩⟩
  have lim (i : I) : (T i).card ≤ Fintype.card I^3 := by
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
