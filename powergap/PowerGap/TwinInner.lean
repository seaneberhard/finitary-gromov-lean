/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRows
public import PowerGap.PairSpace

/-! Harmonicity in a slot survives contraction of other coordinates. This eliminates insertions whose two ends are in the same copy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

variable {J K : E →L[ℝ] E}

omit [Fintype I] [DecidableEq D] in
theorem pair_line (i : I)
    (harm : ∀ y, PairHarmonic J K (reframe (splitAt i D) b v y))
    (m : UnitIndex J K) (f : D → I → D)
    (head : ∀ a, f a i = a) (tail : ∀ a d k, k ≠ i → f a k = f d k) :
    ∑ a, ⟪mat (unitTensor J K m) (b a),v (f a)⟫ = 0 := by
  by_cases hn : Nonempty D
  · let y : {k // k ≠ i} → D := fun k => f (Classical.choice hn) k
    have e (a) : (splitAt i D).symm (a,y) = f a := by
      apply (splitAt i D).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (head a).symm (funext fun k => tail _ _ _ k.2)
    have m' : unitTensor J K m ∈ pairSpace J K :=
      (stdOrthonormalBasis ℝ (pairSpace J K) m).prop
    obtain ⟨⟨x,y',z,w⟩,eq⟩ := m'
    have u : ⟪unitTensor J K m,reframe (splitAt i D) b v y⟫ = 0 := by
      rw [← eq]
      exact harm y x y' z w
    rw [pair_inner b] at u
    simpa only [reframe,pack_at,e] using u
  have : IsEmpty D := ⟨fun z => hn ⟨z⟩⟩
  rw [Fintype.sum_empty]

def twinHead {A : Type} (i : A) : Twin A := Sum.inl (Sum.inl i)

omit [DecidableEq D] [Fintype I] in
theorem twin_line (i : s) (z : {k // k ∉ s} → D)
    (harm : ∀ y, PairHarmonic J K (reframe (splitAt i.val D) b v y))
    (m : UnitIndex J K) (x : D → Twin s → D) (hx : ∀ a, x a (twinHead i) = a)
    (tail : ∀ a d k, k ≠ twinHead i → x a k = x d k) :
    ∑ a, ⟪mat (unitTensor J K m) (b a),
      v ((splitSet s D).symm ((twinEquiv s D (x a)).1.1,z))⟫ = 0 := by
  let e := splitSet s D
  let g (a : D) := (twinEquiv s D (x a)).1.1
  let f (a : D) := e.symm (g a,z)
  have yes (a) (k : s) : f a k = x a (twinHead k) :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply (g a,z))) k
  have no (a) (k : {k // k ∉ s}) : f a k = z k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (g a,z))) k
  refine pair_line b v i.val harm m f (fun a => (yes a i).trans (hx a)) ?_
  intro a d k hk
  by_cases h : k ∈ s
  · rw [yes a ⟨k,h⟩,yes d ⟨k,h⟩]
    exact tail _ _ _ (by simp [twinHead,Subtype.ext_iff,hk])
  exact (no a ⟨k,h⟩).trans (no d ⟨k,h⟩).symm

omit [DecidableEq D] in
theorem twin_inner (d : OrthonormalBasis (Twin s → D) ℝ F)
    (i : s) (harm : ∀ y, PairHarmonic J K (reframe (splitAt i.val D) b v y))
    (m : UnitIndex J K) (X : Tail (twinHead i) D) :
    ⟪insertPair b d (twinHead i) (unitTensor J K m) X,pack d (twinRows b s v)⟫ = 0 := by
  let j := twinHead i
  let e := splitAt j D
  rw [pair_inner d,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun y _ => ?_
  let x := fun a => e.symm (a,y)
  have head (a) : x a j = a := congrArg Prod.fst (e.apply_symm_apply _)
  have tail (a d k) (h : k ≠ j) : x a k = x d k := by
    simp [x,e,splitAt,Equiv.piSplitAt_symm_apply,h]
  let r : s → D := fun k => y ⟨.inl (.inr k),by simp [j,twinHead]⟩
  let u := y ⟨.inr (),by simp [j,twinHead]⟩
  have h₁ (a) : (twinEquiv s D (x a)).1.2 = r := by
    funext k
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (a,y))) ⟨.inl (.inr k),by simp [j,twinHead]⟩
  have h₂ (a) : (twinEquiv s D (x a)).2 = u :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (a,y))) ⟨.inr (),by simp [j,twinHead]⟩
  have h₃ (a) : (splitAt j D (x a)).2 = y := congrArg Prod.snd (e.apply_symm_apply _)
  change (∑ a, ⟪mat (insertPair b d j (unitTensor J K m) X) (d (x a)),
    mat (pack d (twinRows b s v)) (d (x a))⟫) = 0
  simp only [insert_entry,h₃,head,pack_at,twinRows,mixedRows_basis,h₁,h₂,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  rw [← mul_sum,← mul_sum,twin_line b s v i z harm m x head tail,mul_zero,mul_zero]

end Sketch
end BGT.Gap.Power.Rotations
