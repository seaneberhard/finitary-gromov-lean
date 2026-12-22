/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDisjointProduct
public import PowerGap.IntervalPilotFifthRemainder
public import PowerGap.IntervalPilotMeetingPairs
public import PowerGap.IntervalPilotScaledOverlap
public import PowerGap.PilotPrelude

/-! Use seven disjoint partial sums to improve the bound on the first sum of purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

omit [DecidableEq I] in
theorem sector_disjoint (f : I → Fin 7) (a b : Fin 7) (n : a ≠ b) :
    Disjoint (sector f a) (sector f b) := by
  exact disjoint_left.mpr fun _ h g => n
    (((mem_filter.mp h).2).symm.trans (mem_filter.mp g).2)

theorem seven_room {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n) (jp : 0 ≤ j)
    (flat : d*n ≤ 10) (fit : 10^7*j^7 ≤ d^6*c^7) :
    (j*n)^7*d ≤ c^7 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 6)
  calc
    d^6*((j*n)^7*d) = (d*n)^7*j^7 := by ring
    _ ≤ 10^7*j^7 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 7) (by positivity)
    _ ≤ _ := fit

set_option maxHeartbeats 1000000 in
theorem purity_seven (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : stepSize v^7*(finrank ℝ E:ℝ) ≤ δ^7) :
    ∑ i, purity (splitAt i D) v ≤ 10^20*θ+100*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans ?_
  let c := ‖∑ i, block v {i}‖
  have p := one_family b cap
  by_contra! hi
  obtain ⟨x,n,e⟩ := p.attain hi (by positivity)
  change 10^20*θ+100*δ < c at hi
  have cp : 0 ≤ c := norm_nonneg (∑ i, block v {i})
  obtain ⟨f,a⟩ := sector_balance p n cp e (by linarith only [hi,extra])
  let l : List (Fin 7) := [1,2,3,4,5,6]
  have up : ‖singlePart v (sector f 0) * (l.map (fun i => singlePart v (sector f i))).prod‖ ≤ δ^7 :=
    (disjoint_product v (sector_disjoint f) 0 l (by decide)).trans fit
  have z := seven_operator (A := fun i => singlePart v (sector f i)) cp n
    (fun i => p.portion (sector f i)) a (0::l) rfl
  rw [List.map_cons,List.prod_cons] at z
  have large : 100*δ < c := by linarith only [hi,tt]
  linarith only [z,up,pow_lt_pow_left₀ large (by positivity) (by decide : (7:ℕ) ≠ 0),
    pow_nonneg extra 7]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Seven colors on single slots, incident sums on pairs and the sixth-order remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem sixth_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 10^7*(Fintype.card I:ℝ)^7 ≤ (finrank ℝ E:ℝ)^6*θ₀^7)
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
      (2 / (Fintype.card M:ℝ))^5*(6*(Fintype.card I:ℝ)^4) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^6) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_seven b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (seven_room dp (norm_nonneg _) (by positivity) flat fit₁)
  have t := purity_two_incident b norm cap cp fit₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  have g := triple_adjusted b norm cap dp flat (by positivity) wp f₀
    (le_trans (by positivity) lo) fit₄ lo mid
  have r := purity_four_estimate b norm dp flat fit₃
  have j5 : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤
      6*(Fintype.card I:ℝ)^4 := by
    have h := degree_purity 4 b norm dp flat fit₃
    norm_num at h
    exact h
  have q := sixth_variance M norm s t g r j5 size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the number of sets with two or more common slots at any order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def common_two (a : CutSet I (m+1)) : Finset (CutSet I (m+1)) :=
  univ.filter fun b => 2 ≤ (a.val ∩ b.val).card

theorem common_two_sym (a b : CutSet I (m+1)) : b ∈ common_two a ↔ a ∈ common_two b := by
  simp only [common_two,mem_filter,mem_univ,true_and,inter_comm]

theorem common_one {a b : CutSet I (m+1)} (h : b ∈ degree_meets a) (p : b ∉ common_two a) :
    ∃ i, a.val ∩ b.val = {i} := by
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
  have r := card_pos.mpr (show (a.val ∩ b.val).Nonempty from ⟨i,mem_inter.mpr ⟨v,w⟩⟩)
  simp only [common_two,mem_filter,mem_univ,true_and] at p
  exact card_eq_one.mp (by omega)

theorem common_two_count (a : CutSet I (m+1)) :
    (common_two a).card ≤ (m+2).choose 2*Fintype.card I^m := by
  let T := fun s : Finset I => ((univ : Finset I).powersetCard m).image (fun z => z ∪ s)
  have inc : (common_two a).image Subtype.val ⊆ (a.val.powersetCard 2).biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨s,h,e⟩ := exists_subset_card_eq (mem_filter.mp hb).2
    have lef : s ⊆ a.val := h.trans inter_subset_left
    have rig : s ⊆ b.val := h.trans inter_subset_right
    have v : (b.val \ s).card = m := by
      rw [card_sdiff_of_subset rig,(mem_powersetCard.mp b.property).2,e]
      omega
    refine mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨lef,e⟩,mem_image.mpr
      ⟨_,mem_powersetCard.mpr ⟨subset_univ _,v⟩,sdiff_union_of_subset rig⟩⟩
  have lim (i : Finset I) : (T i).card ≤ Fintype.card I^m := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val.powersetCard 2) => lim i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Five nearly balanced factors at a density down to one in 625. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
theorem sparse_step {T : E →L[ℝ] E} {y : E} {b : ℝ} (cp : 0 ≤ c)
    (bp : 0 ≤ b) (bc : b ≤ c) (h : ‖T‖ ≤ c) (one : ‖T x-b • x‖ ≤ c/10^16)
    {k : ℕ} (v : ‖y-b^k • x‖ ≤ k*c^k/10^16) :
    ‖T y-b^(k+1) • x‖ ≤ (↑(k+1:ℕ):ℝ)*c^(k+1)/10^16 := by
  rw [show T y-b^(k+1) • x = T (y-b^k • x)+b^k • (T x-b • x) by
    rw [map_sub,map_smul,smul_sub,smul_smul,pow_succ]; abel]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((T.le_opNorm _).trans
    (mul_le_mul h v (norm_nonneg _) cp)) (show _ ≤ c^k*(c/10^16) from ?_)) ?_)
  · rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _)]
    exact mul_le_mul (pow_le_pow_left₀ bp bc k) one (norm_nonneg _) (pow_nonneg cp _)
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem sparse_product {W X Y Z V : E →L[ℝ] E} {b : ℝ} (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (lo : c ≤ 625*b) (bc : b ≤ c)
    (w : ‖W‖ ≤ c) (u : ‖X‖ ≤ c) (y : ‖Y‖ ≤ c) (z : ‖Z‖ ≤ c) (v : ‖V‖ ≤ c)
    (aw : ‖W x-b • x‖ ≤ c/10^16) (ax : ‖X x-b • x‖ ≤ c/10^16)
    (ay : ‖Y x-b • x‖ ≤ c/10^16) (az : ‖Z x-b • x‖ ≤ c/10^16)
    (av : ‖V x-b • x‖ ≤ c/10^16) :
    c^5 ≤ 10^16*‖W*(X*(Y*(Z*V)))‖ := by
  have bp : 0 ≤ b := by linarith only [lo,cp]
  have o := sparse_step (k := 0) (y := x) cp bp bc v av (by simp)
  have a := sparse_step cp bp bc z az o
  have e := sparse_step cp bp bc y ay a
  have d := sparse_step cp bp bc u ax e
  have g := sparse_step cp bp bc w aw d
  have f := (norm_le_norm_sub_add (b^5 • x) (W (X (Y (Z (V x)))))).trans
    (add_le_add (by rw [norm_sub_rev]) ((W*(X*(Y*(Z*V)))).le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _),n] at f
  norm_num at f g
  linarith only [f,g,pow_le_pow_left₀ cp lo 5,pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Balance five colors with a smaller relative error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
theorem sparse_good (A : I → E →L[ℝ] E) (p : 0 ≤ c) (sz : ∀ i, (S i).card = h)
    (e : (∑ i, A i) x = c • x)
    (b : ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ θ*c)
    (large : 10^34*θ ≤ c) :
    ∃ f : J → Fin 5, ∀ a : Fin 5,
      ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖ ≤ c/10^16 := by
  let err (a : Fin 5) (f : J → Fin 5) :=
    ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖^2
  have each (a : Fin 5) : univ.expect (err a) ≤ θ*c := by
    have m := paint_variance a (fun i => A i x) sz
    simp only [← sum_apply,e,smul_smul] at m
    exact m.le.trans b
  obtain ⟨f,a⟩ := mean_witness (fun f => ∑ i, err i f)
  rw [expect_sum_comm] at a
  have z := a.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  refine ⟨f,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  refine (single_le_sum (f := fun b => err b f) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (z.trans ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right large p,sq_nonneg c]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A fifth-power bound for supports through size four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option maxHeartbeats 800000 in
theorem sparse_sum {b : ℝ} (p : PosFamily A θ) (bp : 0 ≤ b) (pd : 0 ≤ δ) (cp : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^5*δ ≤ c^5)
    (sz : ∀ i, (S i).card = h) (size : h ≤ 4)
    (variance : ∀ x, ‖x‖ = 1 → (∑ i, A i) x = ‖∑ i, A i‖ • x →
      ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ b*‖∑ i, A i‖)
    (distinct : ∀ i j k l m,
      Disjoint (S i) (S j) → Disjoint (S i) (S k) → Disjoint (S j) (S k) →
      Disjoint (S i) (S l) → Disjoint (S j) (S l) → Disjoint (S k) (S l) →
      Disjoint (S i) (S m) → Disjoint (S j) (S m) → Disjoint (S k) (S m) →
      Disjoint (S l) (S m) → ‖A i * (A j * (A k * (A l * A m)))‖ ≤ δ) :
    ‖∑ i, A i‖ ≤ 10^34*b+10000*c := by
  by_contra! hi
  obtain ⟨x,n,e⟩ := p.attain hi (by positivity)
  let u := ‖∑ i, A i‖
  change 10^34*b+10000*c < u at hi
  have up : 0 ≤ u := norm_nonneg _
  obtain ⟨f,g⟩ := sparse_good A up sz e (variance x n e)
    (by linarith only [hi,cp])
  have lo : u ≤ 625*(paintMean h*u) := by
    have low : (1/5:ℝ)^4 ≤ paintMean h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    linarith only [mul_le_mul_of_nonneg_right low up]
  have bc : paintMean h*u ≤ u := mul_le_of_le_one_left up
    (pow_le_one₀ (by norm_num) (by norm_num))
  have z (a : Fin 5) := p.portion (colorCell S a f)
  have y := sparse_product up n lo bc (z 0) (z 1) (z 2) (z 3) (z 4)
    (g 0) (g 1) (g 2) (g 3) (g 4)
  have l := (paint_product_le f pd distinct).trans fit
  have v : 10000*c < u := by linarith only [hi,bp]
  linarith only [y,l,pow_lt_pow_left₀ v (by positivity) (by decide : (5:ℕ) ≠ 0),pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The coloring variance separates one common slot from all larger intersections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable [DecidableEq I]

omit [FiniteDimensional ℝ E] [Fintype J] in
theorem sparse_cov (p : PosFamily A 1) (N M : I → Finset I) {r u : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, (M i).card ≤ u) (rev : ∀ i j, j ∈ M i ↔ i ∈ M j)
    (tp : 0 ≤ θ) (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x)
    (mid : ∀ i j, j ∈ N i → j ∉ M i →
      2*⟪A i x,A j x⟫ ≤ θ*(⟪A i x,x⟫+⟪A j x,x⟫))
    (far : ∀ i j, j ∉ N i → Disjoint (S i) (S j)) :
    ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ (↑u+θ*r)*c := by
  have weight (i j : I) {b : ℝ} (bp : 0 ≤ b) (h : 2*⟪A i x,A j x⟫ ≤ b) :
      2*(paintCov (S i) (S j)*⟪A i x,A j x⟫) ≤ b := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (paint_bounds _ _).1).trans
      (mul_le_of_le_one_left bp (paint_bounds _ _).2)
  have z := overlap_classes N M card sym small rev (fun i => ⟪A i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => paintCov (S i) (S j)*⟪A i x,A j x⟫) (le_refl 0) tp
    (fun i j => by
      refine weight i j (add_nonneg ((p i).2.1 x) ((p j).2.1 x)) ?_
      have a := norm_sub_sq_real (A i x) (A j x)
      have b := (p i).2.2 x
      have d := (p j).2.2 x
      linarith only [a,b,d,sq_nonneg ‖A i x-A j x‖])
    (fun i j y n => weight i j (mul_nonneg tp (add_nonneg ((p i).2.1 x) ((p j).2.1 x)))
      (mid i j y n))
    (fun i j y => by rw [paint_zero (far i j y),zero_mul])
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one,mul_zero,add_zero] at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use the five-color bound with the one-slot cap at orders three and four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option maxHeartbeats 1300000 in
theorem sparse_purity (m : ℕ) (low : m+2 ≤ 4) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : ((Fintype.card I:ℝ)^(m+2))^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ δ^5) :
    ∑ s ∈ (univ : Finset I).powersetCard (m+2), purity (splitSet s D) v ≤
      10^34*((↑((m+2).choose 2*Fintype.card I^m):ℝ)+w*↑((m+2)*Fintype.card I^(m+1)))+
        10000*δ := by
  let S := (univ : Finset I).powersetCard (m+2)
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (CutSet I (m+1)):ℝ) ≤ (Fintype.card I:ℝ)^(m+2) := by
    exact_mod_cast (slot_degree_count (I := I) (m := m+1))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 5)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^5 by positivity)
  have q := block_family (fun s : CutSet I (m+1) => s.val) norm
  refine (tested_sum (fun s : CutSet I (m+1) => block v s.val) _ (rows_small norm)).trans
    (sparse_sum (I := CutSet I (m+1)) (J := I) (S := fun i : CutSet I (m+1) => i.val)
      (h := m+2) (A := fun s : CutSet I (m+1) => block v s.val)
      (b := (↑((m+2).choose 2*Fintype.card I^m):ℝ)+w*↑((m+2)*Fintype.card I^(m+1)))
      (δ := (finrank ℝ E:ℝ)*‖mat (raw v)‖^5) q (by positivity) (by positivity) extra
      (h.trans fit) (fun i => (mem_powersetCard.mp i.property).2) low ?_ ?_)
  · intro x a e
    refine sparse_cov (S := fun i : CutSet I (m+1) => i.val) q
      degree_meets common_two degree_meets_count degree_meets_sym
      common_two_count common_two_sym p a e ?_ (fun _ _ h => degree_far_disjoint h)
    intro i k h n
    obtain ⟨y,r⟩ := common_one h n
    refine crossed_blocks p ?_ x
    rw [r]
    exact (family_test (one_family b cap) y _ (rows_small norm) tp).trans u
  exact fun a z r p q => five_cap (s := a.val) (t := z.val) (r := r.val)
    (p := p.val) (q := q.val) b v

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Simultaneous bounds for triples and quadruples with one change of scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem scale_tail {j d n c : ℝ} (m : ℕ) (jp : 0 ≤ j)
    (fit : (j^2)^5*(d*n^5) ≤ c^5) :
    (j^(m+2))^5*(d*n^5) ≤ (c*j^m)^5 := by
  rw [pow_add,mul_pow,mul_assoc,mul_comm ((j^m)^5),mul_pow c]
  exact mul_le_mul_of_nonneg_right fit (by positivity)

set_option maxHeartbeats 1300000 in
theorem sparse_estimates (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w c q : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ c^5)
    (lo : c*(Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q) (cl : 1 ≤ c) :
    (∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ 10^36*q) ∧
    (∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      10^36*q*(Fintype.card I:ℝ)) := by
  have j := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  have r := (le_mul_of_one_le_left j cl).trans lo
  have qp : 0 ≤ q := j.trans r
  constructor
  · have z := sparse_purity 1 (by decide) b norm cap tp p u
      (by positivity : 0 ≤ c*(Fintype.card I:ℝ)^1) (scale_tail _ j fit)
    norm_num [Nat.choose] at z
    linarith only [z,lo,mid,r,qp]
  have z := sparse_purity 2 (by decide) b norm cap tp p u
    (by positivity : 0 ≤ c*(Fintype.card I:ℝ)^2) (scale_tail _ j fit)
  norm_num [Nat.choose] at z
  linarith only [z,mul_le_mul_of_nonneg_right lo j,mul_le_mul_of_nonneg_right r j,
    mul_le_mul_of_nonneg_right mid j, mul_nonneg qp j]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A geometric remainder starting at the seventh order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def sevenTailCost (β : ℝ) (k : ℕ) := if 7 ≤ k then β^k else 0

theorem seven_tail_total (n : ℕ) {β : ℝ} (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • sevenTailCost β k ≤ 2*((n:ℝ)*β)^7 := by
  match n with
  | 0 => simp [sevenTailCost]
  | 1 => simp [sevenTailCost,sum_range_succ]; positivity
  | 2 => simp [sevenTailCost,sum_range_succ]; positivity
  | 3 => simp [sevenTailCost,sum_range_succ]; positivity
  | 4 => simp [sevenTailCost,sum_range_succ]; positivity
  | 5 => simp [sevenTailCost,sum_range_succ]; positivity
  | m+6 =>
    let n := m+6
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1+1+1+1+1+1) • sevenTailCost β (k+1+1+1+1+1+1+1) ≤ ((n:ℝ)*β)^7*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,sevenTailCost,ite_eq_left (by omega),
        ← pow_add,show 7+k = k+1+1+1+1+1+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (by positivity))
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [show sevenTailCost β 0 = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1+1+1+1+1) = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1+1+1+1+1+1) = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1) = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1+1+1+1) = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1+1+1) = 0 by simp [sevenTailCost],
      show sevenTailCost β (0+1+1) = 0 by simp [sevenTailCost],smul_zero,add_zero]
    exact b.trans_eq (mul_comm _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem seven_order_sum (f : Finset I → ℝ) {β : ℝ}
    (p : 0 ≤ β) (fit : (Fintype.card I:ℝ)*β ≤ 1/2)
    (high : ∀ s, 7 ≤ s.card → f s ≤ β^s.card) :
    ∑ s ∈ (univ : Finset I).powerset.erase ∅, f s ≤
      (∑ i : I, f {i}) + (∑ s ∈ (univ : Finset I).powersetCard 2, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 3, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 4, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 5, f s) +
      (∑ s ∈ (univ : Finset I).powersetCard 6, f s) +
        2*((Fintype.card I:ℝ)*β)^7 := by
  let g := fun s : Finset I => (if s.card = 1 then f s else 0) +
    (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) +
    (if s.card = 4 then f s else 0) + (if s.card = 5 then f s else 0) +
    (if s.card = 6 then f s else 0) + sevenTailCost β s.card
  have a (s : Finset I) (h : s ∈ univ.powerset.erase ∅) : f s ≤ g s := by
    have k := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
    by_cases t : 7 ≤ s.card
    · simpa [g,sevenTailCost,t,show s.card ≠ 1 by omega,show s.card ≠ 2 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 4 by omega,show s.card ≠ 5 by omega,show s.card ≠ 6 by omega] using high s t
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 ∨ s.card = 6 by omega) with e | e | e | e | e | e <;> simp [g,sevenTailCost,e]
  refine (sum_le_sum a).trans ?_
  rw [sum_erase_eq_sub (by simp),show g ∅ = 0 by simp [g,sevenTailCost],sub_zero]
  unfold g
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,order_part,order_part,order_part,order_part,order_part,order_part,powersetCard_one,sum_map,
    sum_powerset_apply_card (sevenTailCost β),card_univ]
  exact add_le_add le_rfl (seven_tail_total _ p fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Sign sampling using the first six sums of purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem seventh_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b c d e f : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (third : ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ c)
    (four : ∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤ d)
    (five : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤ e)
    (six : ∑ s ∈ (univ : Finset I).powersetCard 6, purity (splitSet s D) v ≤ f)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b + (2 / (Fintype.card M:ℝ))^3*c +
        (2 / (Fintype.card M:ℝ))^4*d + (2 / (Fintype.card M:ℝ))^5*e +
        (2 / (Fintype.card M:ℝ))^6*f + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^7 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (seven_order_sum _ p fit ?_).trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_) le_rfl)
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

  · refine le_trans ?_ (mul_le_mul_of_nonneg_left six (pow_nonneg p 6))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the first six orders and the geometric tail with a common set of lists. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem seventh_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 10^7*(Fintype.card I:ℝ)^7 ≤ (finrank ℝ E:ℝ)^6*θ₀^7)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₀ : (Fintype.card I:ℝ)^5*(2*θ)^4 ≤ c^5)
    (fit₂ : 100000*((Fintype.card I:ℝ)^2)^5 ≤ (finrank ℝ E:ℝ)^4*c^5)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    {q : ℝ} (cl : 1 ≤ c)
    (lo : c*(Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(10^20*(2*θ₀)+100*θ₀) +
      (2 / (Fintype.card M:ℝ))^2*(10^20*(10^20*1+100*c)+100*c) +
      (2 / (Fintype.card M:ℝ))^3*(10^36*q) +
      (2 / (Fintype.card M:ℝ))^4*(10^36*q*(Fintype.card I:ℝ)) +
      (2 / (Fintype.card M:ℝ))^5*(6*(Fintype.card I:ℝ)^4) +
      (2 / (Fintype.card M:ℝ))^6*(7*(Fintype.card I:ℝ)^5) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^7) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_seven b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (seven_room dp (norm_nonneg _) (by positivity) flat fit₁)
  have t := purity_two_incident b norm cap cp fit₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  obtain ⟨g,r⟩ := sparse_estimates b norm cap (by positivity) wp f₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂) lo mid cl
  have j5 : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤
      6*(Fintype.card I:ℝ)^4 := by
    have h := degree_purity 4 b norm dp flat fit₃
    norm_num at h
    exact h
  have j6 : ∑ s ∈ (univ : Finset I).powersetCard 6, purity (splitSet s D) v ≤
      7*(Fintype.card I:ℝ)^5 := by
    have h := degree_purity 5 b norm dp flat fit₃
    norm_num at h
    exact h
  have q := seventh_variance M norm s t g r j5 j6 size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use a single factor of the dimension ratio for all five terms in the variance estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d n θ a b u v w y z : ℝ}

theorem fifth_scale (p : 0 < d) (dim : d ≤ n) (tp : 0 ≤ θ) :
    n^4*θ^5 ≤ d^4*(θ*samplingScale n d)^5 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 4 ≤ 5)
  have e : d^4*(samplingScale n d)^4 = n^4 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^4),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem fifth_identity (p : 0 < d) (dim : d ≤ n) :
    n^4 ≤ d^4*(samplingScale n d)^5 := by
  simpa only [one_pow,mul_one,one_mul] using fifth_scale (θ := 1) p dim zero_le_one

theorem fifth_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (y₀ : 0 ≤ y) (z₀ : 0 ≤ z) (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(1+w*b)+100)+y+z+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(1+(w*c)*b)+100*c)+y+z+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right y₀ p,le_mul_of_one_le_right z₀ p,
    le_mul_of_one_le_right v₀ p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Distribute the common dimension ratio once in the triple term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {c d θ a b u v w y z : ℝ}

theorem triple_terms (p : 1 ≤ c) (u₀ : 0 ≤ u) (z₀ : 0 ≤ z) (v₀ : 0 ≤ v)
    (h : 2*(a*(10^20*(2*θ)+100*θ)+u*(10^20*(1+w*b)+100)+y+z+v) ≤ d) :
    2*(a*(10^20*(2*(θ*c))+100*(θ*c))+u*(10^20*(1+(w*c)*b)+100*c)+y*c+z+v) ≤ d*c := by
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans p),
    le_mul_of_one_le_right u₀ p,le_mul_of_one_le_right z₀ p,
    le_mul_of_one_le_right v₀ p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
