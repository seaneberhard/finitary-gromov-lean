/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGramTrace
public import PowerGap.IntervalGramVacant
public import PowerGap.IntervalSteadyLedger
public import PowerGap.IntervalTierRemoval
public import PowerGap.IntervalTwiceInserts
public import PowerGap.PilotPrelude

/-! A diagonal restriction keeps the ordinary slots and fills the missing ones with one exceptional coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

structure DiagonalLift (I W D : Type) where
  inc : I → W
  inj : Injective inc
  fill : D → (I → D) → (W → D)
  keep : ∀ a x l, fill a x (inc l) = x l
  rest : ∀ k, (∃ l, inc l = k) ∨ (∀ a x, fill a x k = a)

namespace DiagonalLift

variable (f : DiagonalLift I W D)

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] in
theorem injective (a : D) : Injective (f.fill a) := by
  intro x y h
  funext l
  rw [← f.keep a x l, ← f.keep a y l,h]

omit [Fintype I] [Fintype W] [Fintype D] [DecidableEq D] in
theorem update_fill (a : D) (x : I → D) (i : I) (d : D) :
    f.fill a (update x i d) = update (f.fill a x) (f.inc i) d := by
  funext k
  rcases f.rest k with ⟨l,rfl⟩|h
  · by_cases e : l = i
    · subst l; rw [f.keep,update_self,update_self]
    rw [f.keep,update_of_ne e,update_of_ne (f.inj.ne e),f.keep]
  by_cases e : k = f.inc i
  · rw [e,f.keep,update_self,update_self]
  rw [update_of_ne e,h,h]

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Omit a specified row and the corresponding column, keeping their two entries equal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {s : Finset I}

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_old (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) (l : ↥(s.erase i)) :
    (peel D hi).symm (a,x) (rr hi l).val = x l :=
  congrArg (fun p => p.2 l) ((peel D hi).apply_symm_apply (a,x))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_new (hi : i ∈ s) (a : D) (x : ↥(s.erase i) → D) :
    (peel D hi).symm (a,x) ⟨i,hi⟩ = a :=
  congrArg Prod.fst ((peel D hi).apply_symm_apply (a,x))

def diagonalRows (D : Type) (hi : i ∈ s) :
    DiagonalLift (↥(s.erase i) ⊕ ↥(s.erase i)) (s ⊕ s) D where
  inc := Sum.map (fun l => (rr hi l).val) (fun l => (rr hi l).val)
  inj := by
    have p : Injective fun l => (rr hi l).val := Subtype.val_injective.comp (rr hi).injective
    rintro (l|l) (m|m) e <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at e ⊢ <;> exact p e
  fill a x := Sum.elim ((peel D hi).symm (a,x ∘ Sum.inl))
                        ((peel D hi).symm (a,x ∘ Sum.inr))
  keep := by
    rintro a x (l|l)
    · exact peel_old hi a (x ∘ Sum.inl) l
    exact peel_old hi a (x ∘ Sum.inr) l
  rest := by
    rintro (l|l)
    · by_cases e : l = ⟨i,hi⟩
      · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inl)
      exact Or.inl ⟨.inl ((rr hi).symm ⟨l,e⟩),rfl⟩
    by_cases e : l = ⟨i,hi⟩
    · subst l; exact Or.inr fun a x => peel_new hi a (x ∘ Sum.inr)
    exact Or.inl ⟨.inr ((rr hi).symm ⟨l,e⟩),rfl⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A coefficient independent of two specified slots is represented on the remaining tensor factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [DecidableEq D] in
theorem ignored_tail [Nonempty D] (j : {a // a ≠ i}) (X : (I → D) → ℝ)
    (h : Ignores i X) (k : Ignores j.val X) :
    ∃ Y : Tail j D, ∀ x, deep j Y x = X x := by
  classical
  let a : D := Classical.choice ‹Nonempty D›
  let extend (z : {m : {l // l ≠ i} // m ≠ j} → D) (l : I) :=
    if p : l = i then a else if r : (⟨l,p⟩ : {l // l ≠ i}) = j then a else z ⟨⟨l,p⟩,r⟩
  let g z := X (extend z)
  refine ⟨vector (tails j D) g,fun x => ?_⟩
  let z : {m : {l // l ≠ i} // m ≠ j} → D := fun l => x l.val.val
  have e : extend z = update (update x i a) j.val a := by
    funext l
    by_cases u : l = i
    · subst l; simp [extend, update_of_ne j.prop.symm]
    by_cases v : l = j.val
    · subst l; simp [extend,j.prop]
    have r : (⟨l,u⟩ : {l // l ≠ i}) ≠ j := fun eq => v (congrArg Subtype.val eq)
    simp [extend,u,r,update_of_ne v,z]
  change ⟪vector _ g,tails j D z⟫ = _
  rw [vector_at]
  unfold g
  rw [e,k,h]

omit [DecidableEq D] in
theorem DiagonalLift.restrict_tail [Nonempty D] (f : DiagonalLift I W D)
    (a : D) (j : {l // l ≠ i}) (X : Tail (⟨f.inc j.val,f.inj.ne j.prop⟩ :
      {l // l ≠ f.inc i}) D) :
    ∃ Y : Tail j D, ∀ x, deep j Y x =
      deep (⟨f.inc j.val,f.inj.ne j.prop⟩ : {l // l ≠ f.inc i}) X (f.fill a x) := by
  let v : {l // l ≠ f.inc i} := ⟨f.inc j.val,f.inj.ne j.prop⟩
  obtain ⟨h,k⟩ := deep_ignores v X
  refine ignored_tail j (fun x => deep v X (f.fill a x)) ?_ ?_
  · intro x d
    simp only [f.update_fill]
    exact h _ _
  intro x d
  simp only [f.update_fill]
  exact k _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A pair linking a retained coordinate to an exceptional one vanishes after the ordinary projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option maxHeartbeats 700000 in
theorem DiagonalLift.slice_piece [Nonempty D] (f : DiagonalLift I W D)
    (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q)
    (p : {l // l ≠ f.inc i} × UnitIndex J K) (X : Tail p.1 D) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b (f.inc i)
          (insertPair b (tails (f.inc i) D) p.1 (unitTensor J K p.2) X) (f.fill a x) := by
  rcases p with ⟨⟨l,hl⟩,v⟩
  rcases f.rest l with ⟨r,rfl⟩|g
  · let j : {l // l ≠ i} := ⟨r,fun e => hl (congrArg f.inc e)⟩
    obtain ⟨Y,y⟩ := f.restrict_tail a j X
    refine ⟨_,insert_mem b (tails i D) j v (trim q j Y),fun x => ?_⟩
    rw [masked_entry h,trim_entry s h,insert_coordinates,insert_coordinates,term,term,y,
      f.keep,f.keep]
  refine ⟨0,(inserts b (tails i D) J K).zero_mem,fun x => ?_⟩
  have e0 : entries b i (firstOp (forbidden J K Q)ᗮ.starProjection 0) x = 0 := by rw [masked_entry h]; simp [entries]
  rw [e0]
  change (0:ℝ) = mask q x * entries b (f.inc i) (insertPair b (tails (f.inc i) D) (⟨l,hl⟩ : {k // k ≠ f.inc i})
    (unitTensor J K v) X) (f.fill a x)
  rw [insert_coordinates,term,f.keep,g a x,mask_first q i x]
  by_cases e : x i ∈ q
  · rw [block_entry s h v e bad,zero_mul,mul_zero]
  simp [gate,e]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The sum of diagonal restrictions of pair insertions is a projected sum of pair insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

namespace DiagonalLift

variable (f : DiagonalLift I W D)

def contract (q : Finset D) (T : (W → D) → ℝ) (x : I → D) :=
  ∑ a ∈ qᶜ, T (f.fill a x)

theorem slice [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q) (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*entries b (f.inc i) H (f.fill a x) := by
  obtain ⟨X,rfl⟩ := u
  choose Y m r using (fun p => f.slice_piece s h a bad p (X p))
  refine ⟨∑ p, Y p,Submodule.sum_mem _ (fun p _ => m p),fun x => ?_⟩
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,assemble,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  exact sum_congr rfl fun p _ => r p x

theorem contracted [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*f.contract q (entries b (f.inc i) H) x := by
  choose Y m r using (fun a : ↥(qᶜ : Finset D) => f.slice s h a.val (mem_compl.mp a.prop) H u)
  refine ⟨∑ a, Y a,Submodule.sum_mem _ (fun a _ => m a),fun x => ?_⟩
  rw [contract,← sum_attach qᶜ]
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,mul_sum,attach_eq_univ]
  exact sum_congr rfl fun p _ => r p x

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The covariance traced against the exceptional projection is the covariance of the restricted tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {s : Finset I} {T : (I → D) → ℝ}

omit [Fintype I] [Fintype D] in
theorem gate_move (hi : i ∈ s) (w : Finset D) (T : (I → D) → ℝ)
    (x : ↥(s.erase i) → D) (a : D) (z : Vacant s → D) :
    layout (s.erase i) (slotGate w i T) x ((back D hi).symm (a,z)) =
      gate w a * layout s T ((peel D hi).symm (a,x)) z := by
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  let y := (back D hi).symm (a,z)
  have e := (splitSet (s.erase i) D).apply_symm_apply (x,y)
  have p : (splitSet (s.erase i) D).symm (x,y) i = a :=
    (congrArg (fun v => v.2 ⟨i,notMem_erase _ _⟩) e).trans
      (congrArg Prod.fst ((back D hi).apply_symm_apply (a,z)))
  rw [layout,slotGate]
  rw [show (splitSet (s.erase i) D).symm (x,(back D hi).symm (a,z)) i = a from p]
  rfl

theorem gate_pair (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x y : ↥(s.erase i) → D) :
    pair (layout (s.erase i) (slotGate qᶜ i T)) (layout (s.erase i) (slotGate qᶜ i T)) x y =
      ∑ a ∈ qᶜ, pair (layout s T) (layout s T)
        ((peel D hi).symm (a,x)) ((peel D hi).symm (a,y)) := by
  rw [pair,← (back D hi).symm.sum_comp,Fintype.sum_prod_type]
  conv_rhs => rw [show qᶜ = univ.filter (fun a => a ∉ q) from by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases v : a ∈ q
  · simp [gate_move hi,gate,v]
  simp [gate_move hi,gate,v,pair]

theorem diagonal_reduced (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    (diagonalRows D hi).contract q (reduced s T) =
      reduced (s.erase i) (slotGate qᶜ i T) := by
  funext x
  exact (gate_pair hi q T (x ∘ Sum.inl) (x ∘ Sum.inr)).symm

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Restricting a tensor to a specified slice does not increase the projected error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem DiagonalLift.slice_point (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) (x : I → D) :
    (mask q x * entries b (f.inc i) T (f.fill a x))^2 ≤
      (entries b (f.inc i) (firstOp Qᗮ.starProjection T) (f.fill a x))^2 := by
  by_cases k : x i ∈ q
  · have le : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
    have w : Qᗮ.starProjection (b (x i)) = b (x i) :=
      starProjection_eq_self_iff.mpr (orthogonal_le le (h.left _ k))
    have y (v : E) : ⟪Qᗮ.starProjection v,b (x i)⟫ = ⟪v,Qᗮ.starProjection (b (x i))⟫ :=
      Qᗮ.starProjection_isSymmetric _ _
    rw [entries,entries,first_apply,f.keep,y,w,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mask_abs _ _))
  rw [mask_first q i,gate,ite_eq_right k,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem DiagonalLift.slice_error (f : DiagonalLift I W D)
    (h : Aligned b q (forbidden J K Q))
    (T : E ⊗[ℝ] Tail (f.inc i) D) (a : D) :
    (∑ x, (mask q x * entries b (f.inc i) T (f.fill a x))^2) ≤
      ‖firstOp Qᗮ.starProjection T‖^2 := by
  rw [← entries_energy b,energy]
  refine (sum_le_sum (fun x _ => f.slice_point h T a x)).trans ?_
  let g y := (entries b (f.inc i) (firstOp Qᗮ.starProjection T) y)^2
  change ∑ x, g (f.fill a x) ≤ ∑ y, g y
  rw [← sum_image (f.injective a).injOn]
  exact sum_le_univ_sum_of_nonneg fun y => sq_nonneg _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The unnormalized partial trace costs at most two powers of the dimension in squared error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Test the reduced tensor before restricting the omitted coordinates to their common diagonal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Apply the smaller-order exclusion before contracting the two omitted slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000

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
      (blockTrack t n h*tower t 318960) (tower t 318840)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (f.contract q (fun x => ⟪T,c x⟫))) ≤ 8*links b J K i (shadow q (f.contract q (fun x => ⟪T,c x⟫)))
      + (Fintype.card D:ℝ)^2 * (tower t 159100)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A covariance test with one extra pair of slots controls the restricted tensor on every set omitting the marked slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem tier_diagonal [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 318960) (tower t 318840)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2)
    (S : Finset I) (hi : i ∈ S) (g : S.card ≤ t^u+1) (j : ↥(S.erase i)) :
    pureCut q (S.erase i) (slotGate qᶜ i T) ≤
      8*links b J K (.inl j) (doubled q (S.erase i) (slotGate qᶜ i T)) +
      (Fintype.card D:ℝ)^2*(tower t 159100)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A subset including the marked slot has zero good projection for the restricted tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The restricted tensor satisfies every ordinary contraction test although the exceptional projection need not preserve the original tolerance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem diagonal_tests [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 318960) (tower t 318840)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (i : I) (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    Tested b J K q (t^u) ((Fintype.card D:ℝ)^2*(tower t 159100)⁻¹) (slotGate qᶜ i T) := by
  intro S hs j
  by_cases z : i ∈ S
  · rw [gate_zero S z]
    have p := tower_pos t 159100
    exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ep _)) (by positivity)
  have w := tier_diagonal a tier rank good captures norm fix (insert i S) (mem_insert_self _ _)
    (by rw [card_insert_of_notMem z]; omega)
  rw [erase_insert z] at w
  exact w j

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Keep the squared energy of the restricted tensor in the sum over all subsets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end
