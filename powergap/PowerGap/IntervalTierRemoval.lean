/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGramTrace
public import PowerGap.IntervalTwiceInserts
public import PowerGap.IntervalWalshTags
public import PowerGap.PilotPrelude

/-! Two insertions with only the first index in common have small cross term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [Fintype I] [Fintype D] in
theorem Ignores.skip (a : Ignores i X) (h : i ≠ j) (x : I → D) (u v : D) :
    X (update (update x i u) j v) = X (update x j v) := by
  rw [update_comm h,a _ _]

theorem three_updates (i j k : I) (T : (I → D) → ℝ) :
    (Fintype.card D:ℝ)^3 * ∑ x, T x =
      ∑ x, ∑ a, ∑ b, ∑ c, T (update (update (update x i a) j b) k c) := by
  rw [update_twice i j (fun x => ∑ c, T (update x k c)),updating_sum,pow_succ,mul_assoc]

theorem two_rows (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) (x y : D → ℝ) :
    2*(∑ i, (∑ j, M i j*x j)*(∑ j, M i j*y j)) ≤ r*(energy x+energy y) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (cost x) (cost y))
  rw [energy,energy,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by
    linarith only [sq_nonneg ((∑ j, M i j*x j)-(∑ j, M i j*y j))]

omit [Fintype I] in
theorem term_local (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (x : I → D) :
    (∑ u, ∑ v, ∑ w,
      term M i j X (update (update (update x i u) j v) k w) *
      term M i k Y (update (update (update x i u) j v) k w)) =
      ∑ u, (∑ v, M u v*Y (update x j v))*(∑ w, M u w*X (update x k w)) := by
  simp only [term,update_of_ne ij,update_of_ne ik,update_of_ne jk,update_self,
    b.skip jk,a.skip ik,d _ _,c.skip ij,sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

theorem term_cross [Nonempty D] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
      energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*((Fintype.card D:ℝ)^2 * ∑ x, term M i j X x * term M i k Y x) ≤
      r*(energy X + energy Y) := by
  have s := sum_le_sum (s := univ) (fun x _ => two_rows M cost
    (fun v => Y (update x j v)) (fun w => X (update x k w)))
  simp only [← mul_sum,← term_local ij ik jk a b c d,← three_updates i j k (fun x => term M i j X x * term M i k Y x),sum_add_distrib,
    energy,updating_sum j (fun x => (Y x)^2),updating_sum k (fun x => (X x)^2)] at s
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card D by positivity)
  unfold energy
  linarith only [s]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Add the diagonal and off-diagonal terms for a family of pair insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [Fintype I] in
theorem off_diagonal (s : Finset I) (f : I → ℝ) (v : I → I → ℝ)
    (pr : 0 ≤ r) (fp : ∀ j, 0 ≤ f j)
    (diag : ∀ j ∈ s, v j j ≤ u*f j)
    (diff : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 2*v j k ≤ r*(f j+f k)) :
    ∑ j ∈ s, ∑ k ∈ s, v j k ≤ (u+s.card*r)*∑ j ∈ s, f j := by
  have b (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
      2*v j k ≤ (if k = j then 2*u*f j else 0) + r*(f j+f k) := by
    split
    next h =>
      subst k
      apply le_add_of_le_of_nonneg _ (mul_nonneg pr (add_nonneg (fp _) (fp _)))
      linarith only [diag j hj]
    next h =>
      rw [zero_add]
      exact diff j hj k hk (Ne.symm h)
  have z (j) (hj : j ∈ s) :
      2*(∑ k ∈ s,v j k) ≤ 2*u*f j + r*(s.card*f j+∑ k ∈ s, f k) := by
    simpa only [← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hj,sum_const,nsmul_eq_mul]
      using sum_le_sum (b j hj)
  have m := sum_le_sum z
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at m
  linarith only [m]

theorem term_sum [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (V : I → (I → D) → ℝ) (ig : ∀ j ∈ s, Ignores i (V j) ∧ Ignores j (V j)) :
    (Fintype.card D:ℝ)^2 * energy (fun x => ∑ j ∈ s, term M i j (V j) x) ≤
      (u+s.card*r)*∑ j ∈ s, energy (V j) := by
  have ne (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  let v := fun j k => (Fintype.card D:ℝ)^2 *
    ∑ x, term M i j (V j) x * term M i k (V k) x
  have b (j) (hj : j ∈ s) : v j j ≤ u*energy (V j) := by
    have a := term_self (ne j hj) (ig j hj).1 (ig j hj).2 M
    simp only [v,← sq]
    exact a.trans_le (mul_le_mul_of_nonneg_right price (ep _))
  refine le_trans ?_ (off_diagonal s _ v rp (fun _ => ep _) b
    (fun j hj k hk z => term_cross (ne j hj) (ne k hk) z
      (ig j hj).1 (ig j hj).2 (ig k hk).1 (ig k hk).2 M cost))
  simp only [v,← mul_sum]
  simp only [energy,sq,sum_mul_sum]
  rw [sum_comm]
  exact le_of_eq (congrArg (fun x : ℝ => ((Fintype.card D:ℝ)*Fintype.card D)*x)
    (sum_congr rfl (fun _ _ => sum_comm)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A Bessel bound for contractions sharing a single specified index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem compress_energy (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) :
    energy (compress M i j T) = energy (traceAt M i j T) / (Fintype.card D:ℝ)^2 := by
  simp only [energy,compress,LinearMap.coe_mk,AddHom.coe_mk,div_pow,sum_div]

theorem compress_bessel [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : (I → D) → ℝ) :
    ∑ j ∈ s, energy (compress M i j T) ≤ (u+s.card*r)*energy T := by
  let X := fun j => traceAt M i j T
  let Y := fun x => ∑ j ∈ s, term M i j (X j) x
  let C := ∑ j ∈ s, energy (X j)
  have diff (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  have z (j) (hj : j ∈ s) := ignores_trace M (diff j hj) T
  have p := term_sum out M rp price cost X z
  have d : (Fintype.card D:ℝ)^2 * (∑ x, T x*Y x) = C := by
    unfold Y C
    simp_rw [mul_sum (s := s)]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [trace_dual (diff j hj) (z j hj).1 (z j hj).2]
    simp only [energy,X,sq]
  have e := sum_mul_sq_le_sq_mul_sq univ T Y
  change _ ≤ energy T * energy Y at e
  let a := (Fintype.card D:ℝ)^2
  have m : C^2 ≤ a*energy T*((u+s.card*r)*C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (mul_nonneg (by unfold a; positivity) (ep _)))
    change C^2 ≤ a*energy T*(a*energy Y)
    calc
      _ = (a * (∑ x, T x*Y x))^2 := congrArg (·^2) d.symm
      _ ≤ _ := by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left e (sq_nonneg a)).trans_eq (by ring)
  simp only [compress_energy,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  change C ≤ _*a
  have ap' : 0 ≤ a := sq_nonneg _
  rcases (sum_nonneg (s := s) fun j _ => ep (X j)).eq_or_lt with q|q
  · change 0 = C at q
    rw [← q]
    exact mul_nonneg (mul_nonneg (add_nonneg ((ap M).trans price)
      (mul_nonneg (by positivity) rp)) (ep _)) ap'
  apply le_of_mul_le_mul_right _ q
  linarith only [m]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Moving two selected indices to the columns after contraction against a projected pair. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def clipped (q : Finset D) (M : D → D → ℝ) (a b : D) :=
  gate q a * gate q b * M a b

def shorten (hi : i ∈ s) (hj : j ∈ s.erase i) (M : D → D → ℝ)
    (T : (s → D) → A → ℝ) (x : ↥((s.erase i).erase j) → D) (z : A) :=
  ∑ a, ∑ b, M a b*T ((twoFront D hi hj).symm ((a,b),x)) z

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem two_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (x : ↥((s.erase i).erase j) → D)
    (a b : D) (z : Vacant s → D) :
    layout s T ((twoFront D hi hj).symm ((a,b),x)) z =
      layout ((s.erase i).erase j) T x ((twoBack D hi hj).symm ((b,a),z)) := by
  change layout s T ((peel D hi).symm (a,(peel D hj).symm (b,x))) z = _
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  change layout (s.erase i) T ((peel D hj).symm (b,x)) ((back D hi).symm (a,z)) = _
  rw [move_layout hj,(peel D hj).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] in
theorem mask_two (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (x : ↥((s.erase i).erase j) → D)
    (a b : D) :
    mask q ((twoFront D hi hj).symm ((a,b),x)) =
      gate q a * (gate q b * mask q x) := by
  change mask q ((peel D hi).symm (a,(peel D hj).symm (b,x))) = _
  rw [mask_peel hi,(peel D hi).apply_symm_apply]
  change gate q a * mask q ((peel D hj).symm (b,x)) = _
  rw [mask_peel hj,(peel D hj).apply_symm_apply]

omit [Fintype I] in
theorem cut_shorten (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (T : (I → D) → ℝ) (M : D → D → ℝ)
    (x : ↥((s.erase i).erase j) → D) (a b : D) (z : Vacant s → D) :
    table q ((s.erase i).erase j) (compress (clipped q M) i j T) x
      ((twoBack D hi hj).symm ((b,a),z)) =
      shorten hi hj M (table q s T) x z / Fintype.card D := by
  rw [table,← two_layout hi hj]
  simp only [layout,compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt,
    front_layout hi hj,(twoFront D hi hj).apply_symm_apply,
    clipped,shorten,table,mask_two hi hj,← mul_div_assoc,mul_sum]
  refine congrArg (fun t : ℝ => t / Fintype.card D) (sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_)
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The complementary restrictions of a scalar pair cancel against a harmonic array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def colours (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (v : UnitIndex J K) (x y : D) := ⟪mat (unitTensor J K v) (b y),b x⟫

theorem block_entry (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∈ q) (c : y ∉ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal _ _).mp (h.left x a) _ (scalar_preserves s (h.right y c) (unit_line _ _ _ _))

theorem block_flip (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∉ q) (c : y ∈ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal' _ _).mp (full_line s (h.left y c) (unit_line _ _ _ _)) _ (h.right x a)

theorem on_block (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    gate q x * gate q y * colours b J K v x y = gate q x * colours b J K v x y := by
  by_cases z : x ∈ q
  · by_cases w : y ∈ q
    · simp [gate,z,w]
    simp [block_entry s h v z w]
  simp [gate,z]

theorem both_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    clipped q (colours b J K v) x y + clipped qᶜ (colours b J K v) x y =
      colours b J K v x y := by
  by_cases z : x ∈ q <;> by_cases w : y ∈ q
  · simp [clipped,gate,z,w]
  · simp [clipped,block_entry s h v z w]
  · simp [clipped,block_flip s h v z w]
  simp [clipped,gate,z,w]

omit [Fintype I] in
theorem cancel_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (i j : I) (T : (I → D) → ℝ)
    (harm : ∀ x, traceAt (colours b J K v) i j T x = 0) :
    compress (clipped q (colours b J K v)) i j T =
      -compress (clipped qᶜ (colours b J K v)) i j T := by
  funext x
  apply eq_neg_of_add_eq_zero_left
  simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,← add_div,traceAt,
    ← sum_add_distrib,← add_mul,both_blocks s h]
  exact div_eq_zero_iff.mpr (.inl (harm x))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The free coordinates in a pair insertion give a function ignoring its two marked slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}

def deep (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :=
  tailEntry j X ((splitAt i D x).2)

omit [DecidableEq D] in
theorem deep_ignores (j : {a // a ≠ i}) (X : Tail j D) :
    Ignores i (deep j X) ∧ Ignores j.val (deep j X) := by
  have e (x : I → D) : deep j X x = ⟪X,tails j D (fun k => x k.val.val)⟫ := rfl
  constructor
  · intro x a
    rw [e,e]
    have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x i a k.val.val) =
        fun k => x k.val.val := by funext k; exact update_of_ne k.val.prop _ _
    rw [p]
  intro x a
  rw [e,e]
  have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x j.val a k.val.val) =
      fun k => x k.val.val := by
    funext k
    exact update_of_ne (fun h => k.prop (Subtype.ext h)) _ _
  rw [p]

omit [DecidableEq D] in
theorem deep_energy (j : {a // a ≠ i}) (X : Tail j D) :
    energy (deep j X) = (Fintype.card D:ℝ)^2*‖X‖^2 := by
  rw [energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [deep,Equiv.apply_symm_apply,sum_const,card_univ,nsmul_eq_mul]
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [tailEntry,Equiv.apply_symm_apply,(tails j D).sum_sq_inner_left,sum_const,
    card_univ,nsmul_eq_mul,sq (Fintype.card D:ℝ),mul_assoc]

omit [DecidableEq D] in
theorem insert_coordinates (b : OrthonormalBasis D ℝ E) (v : UnitIndex J K)
    (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :
    entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x =
      term (colours b J K v) i j.val (deep j X) x := by
  rw [entries,insert_entry,real_inner_smul_left,mul_comm]
  rfl

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Restrict all tail coordinates before projecting the first slot. No invariance assumption is made on the basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}

def trim (q : Finset D) (j : I) (X : Tail j D) :=
  ∑ z, (mask q z * ⟪X,tails j D z⟫) • tails j D z

theorem trim_at (q : Finset D) (j : I) (X : Tail j D) (z : {a // a ≠ j} → D) :
    ⟪trim q j X,tails j D z⟫ = mask q z * ⟪X,tails j D z⟫ := by
  simp [trim,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [Fintype D] in
theorem mask_first (q : Finset D) (i : I) (x : I → D) :
    mask q x = gate q (x i)*mask q (splitAt i D x).2 := by
  unfold mask
  rw [← mul_prod_erase _ _ (mem_univ i),prod_subtype _ (p := fun k => k ≠ i) (by simp)]
  rfl

theorem trim_entry (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :
    gate q (x i)*entries b i (insertPair b (tails i D) j (unitTensor J K v) (trim q j X)) x =
      mask q x*entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x := by
  rw [insert_coordinates,insert_coordinates,term,term,deep,tailEntry,trim_at,mask_first q i x,
    mask_first q j,deep,tailEntry]
  let y := (splitAt i D x).2
  change _ = gate q (x i)*(gate q (x j.val) * mask q (splitAt j D y).2)*_
  have a := on_block s h v (x i) (x j.val)
  calc
    _ = (gate q (x i)*colours b J K v (x i) (x j.val))*
        (mask q (splitAt j D y).2 * ⟪X,tails j D (splitAt j D y).2⟫) := by rw [mul_assoc]
    _ = _ := by rw [← a]; unfold y; ring

theorem trim_insertions (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (H : E ⊗[ℝ] Tail i D) (a : H ∈ inserts b (tails i D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b i H x := by
  obtain ⟨X,rfl⟩ := a
  let Y : Pieces {a // a ≠ i} D J K := fun p => trim q p.1 (X p)
  refine ⟨_,⟨Y,rfl⟩,fun x => ?_⟩
  rw [masked_entry h]
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,entries_sum,mul_sum]
  exact sum_congr rfl fun p _ => trim_entry s h p.2 p.1 (X p) x

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The error of an insertion approximation after screening every coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}

def shadow (q : Finset D) (T : (I → D) → ℝ) (x : I → D) := mask q x*T x

omit [Fintype D] in
theorem overlap (q : Finset D) (T : (I → D) → ℝ) (i : I) (x : I → D) :
    shadow q T x * gate q (x i) = shadow q T x := by
  rw [shadow,mask_first q i]
  by_cases h : x i ∈ q <;> simp [gate,h]

theorem shadow_step (h : Aligned b q (forbidden J K Q)) (T : E ⊗[ℝ] Tail i D)
    (x : I → D) :
    (shadow q (entries b i T) x)^2 ≤ (entries b i (firstOp Qᗮ.starProjection T) x)^2 := by
  by_cases k : x i ∈ q
  · have le : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
    have w : Qᗮ.starProjection (b (x i)) = b (x i) :=
      starProjection_eq_self_iff.mpr (orthogonal_le le (h.left _ k))
    have y (v : E) : ⟪Qᗮ.starProjection v,b (x i)⟫ = ⟪v,Qᗮ.starProjection (b (x i))⟫ :=
      Qᗮ.starProjection_isSymmetric _ _
    rw [entries,first_apply,y,w,shadow,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mask_abs _ _))
  rw [shadow,mask_first q i,gate,ite_eq_right k,zero_mul,zero_mul]
  simpa using sq_nonneg (entries b i (firstOp Qᗮ.starProjection T) x)

theorem shadow_error (h : Aligned b q (forbidden J K Q))
    (T H G : E ⊗[ℝ] Tail i D)
    (eq : ∀ x, entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b i H x) :
    energy (fun x => shadow q (entries b i T) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x) ≤
      ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  rw [← entries_energy b]
  refine sum_le_sum fun x _ => ?_
  simp only [eq,shadow,← mul_sub,← entries_sub]
  exact shadow_step h (T-H) x

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Dual estimates for the individual terms and the sum of squared tail norms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}

omit [DecidableEq D] in
theorem test_coordinate [Nonempty D] (b : OrthonormalBasis D ℝ E) (v : UnitIndex J K)
    (j : {a // a ≠ i}) (X : Tail j D) (T : (I → D) → ℝ) :
    (∑ x, T x*entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x)^2 ≤
      energy (compress (colours b J K v) i j.val T)*‖X‖^2 := by
  let M := colours b J K v
  let d : ℝ := Fintype.card D
  have a : 0 < d := by unfold d; positivity
  obtain ⟨u,w⟩ := deep_ignores j X
  have z := trace_dual (Ne.symm j.prop) u w T M
  have q := sum_mul_sq_le_sq_mul_sq univ (traceAt M i j.val T) (deep j X)
  rw [← z] at q
  change (d^2*_)^2 ≤ energy (traceAt M i j.val T)*energy (deep j X) at q
  rw [mul_pow,deep_energy] at q
  simp only [insert_coordinates,compress_energy]
  apply le_of_mul_le_mul_left _ (show 0 < (d^2)^2 by positivity)
  refine q.trans_eq ?_
  change _ * (d^2*‖X‖^2) = _ * (_ / d^2 * ‖X‖^2)
  field_simp
  exact mul_comm _ _

omit [DecidableEq D] in
theorem tail_mass (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (X : Pieces {a // a ≠ i} D J K) :
    (∑ p, ‖X p‖^2) ≤ 2*‖assemble b (tails i D) J K X‖^2 := by
  let V := fun p : {a // a ≠ i} × UnitIndex J K =>
    insertPair b (tails i D) p.1 (unitTensor J K p.2) (X p)
  have n (p) : ‖V p‖ = ‖X p‖ := by unfold V; rw [insert_norm,unit_norm,mul_one]
  have z := square_energy (X := V) (by positivity) small
    (fun p q h => by rw [n,n]; exact piece_cross b _ s X p q h)
  simp only [n] at z
  exact z

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The dual pairing with any synthesis is bounded by the sum of pair energies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}

def links (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (i : I) (T : (I → D) → ℝ) :=
  ∑ p : {a // a ≠ i} × UnitIndex J K,
    energy (compress (colours b J K p.2) i p.1.val T)

theorem pay_test {x y z : ℝ} (p : 0 ≤ y) (h : x^2 ≤ y*z^2) :
    2*x ≤ 8*y + z^2/8 := by
  by_contra! a
  have u : 0 ≤ 8*y + z^2/8 := by positivity
  nlinarith only [h,pow_lt_pow_left₀ a u (by decide : (2:ℕ) ≠ 0),sq_nonneg (8*y-z^2/8)]

omit [DecidableEq D] in
theorem test_insertions [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (T : (I → D) → ℝ) (H : E ⊗[ℝ] Tail i D)
    (a : H ∈ inserts b (tails i D) J K) :
    2*(∑ x, T x*entries b i H x) ≤ 8*links b J K i T + ‖H‖^2/4 := by
  obtain ⟨X,rfl⟩ := a
  have g (p : {a // a ≠ i} × UnitIndex J K) (_ : p ∈ univ) :=
    pay_test (ep _) (test_coordinate b p.2 p.1 (X p) T)
  have k := sum_le_sum g
  simp only [sum_add_distrib,← mul_sum,← sum_div] at k
  rw [sum_comm (s := univ) (t := univ)
    (f := fun (p : {a // a ≠ i} × UnitIndex J K) x => T x*entries b i (insertPair b (tails i D) p.1
      (unitTensor J K p.2) (X p)) x)] at k
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,entries_sum]
  simp only [mul_sum]
  simp only [mul_sum] at k
  refine k.trans (add_le_add ?_ ?_)
  · simp only [links,mul_sum,le_refl]
  have w := tail_mass b s pos small X
  change _ ≤ ‖assemble b (tails i D) J K X‖^2/4
  linarith only [w]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An estimate for the full masked tensor by all the contractions at one slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open Function

variable {j : {a // a ≠ i}}


omit [DecidableEq D] in
theorem projected_large (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ P:ℝ)+Fintype.card ({a // a ≠ i} × UnitIndex J K)) ≤
      (finrank ℝ E:ℝ))
    (G : E ⊗[ℝ] Tail i D) (g : G ∈ inserts b (tails i D) J K) :
    ‖G‖^2/4 ≤ ‖firstOp Pᗮ.starProjection G‖^2 := by
  have v := insertion_rank b (tails i D) s pos small P G g
  have low : ‖firstOp P.starProjection G‖ ≤ ‖G‖/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : (0:ℝ) < finrank ℝ E)
    linarith only [v,mul_le_mul_of_nonneg_right room (sq_nonneg ‖G‖)]
  rw [first_orth]
  have bd : ‖G‖/2 ≤ ‖G - firstOp P.starProjection G‖ := by
    linarith only [low,norm_le_norm_sub_add G (firstOp P.starProjection G)]
  linarith only [pow_le_pow_left₀ (by positivity) bd 2]

omit [DecidableEq D] in
theorem energy_sub (f g : (I → D) → ℝ) :
    energy (fun x => f x - g x) = energy f + energy g - 2*(∑ x, f x*g x) := by
  simp only [energy, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem masked_estimate [Nonempty D] (s : ScalarList J K)
    (h : Aligned b q (forbidden J K Q)) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (room : 8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card
      ({a // a ≠ i} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ))
    (T H : E ⊗[ℝ] Tail i D) (a : H ∈ inserts b (tails i D) J K) :
    energy (shadow q (entries b i T)) ≤ 8*links b J K i (shadow q (entries b i T))
      + ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  obtain ⟨G,g,eq⟩ := trim_insertions s h H a
  have e := shadow_error h T H G eq
  rw [energy_sub,entries_energy] at e
  simp only [masked_entry h, ← mul_assoc, overlap] at e
  linarith only [e, projected_large b s pos small room G g,
    test_insertions b s pos small (shadow q (entries b i T)) G g]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Room for the variable order of the doubled tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem tier_space {u : ℕ} (bound : u ≤ 159050) (a : Ready big n h l U J K)
    (ord : Fintype.card I ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) :
    0 < finrank ℝ E ∧
    2*(Fintype.card ({j // j ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    2*(Fintype.card ({j // j ≠ i} × UnitIndex J K):ℝ) ≤ (power t (u/2+20))^2 ∧
    8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card ({j // j ≠ i} × UnitIndex J K)) ≤
      (finrank ℝ E:ℝ) := by
  have p : 0 < t := by omega
  have pos := (pow_pos p _).trans_le a.rank
  have m : Fintype.card ({j // j ≠ i} × UnitIndex J K) ≤ 4*t^(u+1) := by
    rw [Fintype.card_prod,mul_comm 4]
    exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ord)
      ((Fintype.card_fin _).le.trans (pair_dim _ _))
  have charge : 2*Fintype.card ({j // j ≠ i} × UnitIndex J K) ≤ t^(u+2) := by
    refine (show _ ≤ 8*t^(u+1) by omega).trans ?_
    rw [pow_succ' t (u+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨pos,Real.le_sqrt_of_sq_le ?_,?_,?_⟩
  · have v := (Nat.pow_le_pow_left charge 2).trans (show (t^(u+2))^2 ≤ finrank ℝ E by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right p (by omega)).trans a.rank)
    exact_mod_cast v
  · unfold power
    exact_mod_cast charge.trans (show t^(u+2) ≤ (t^(u/2+20))^2 by rw [← pow_mul]; exact Nat.pow_le_pow_right p (by omega))
  have y := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank)
  have w := m.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right p (by have := splitSize_lo t (finrank ℝ E); omega : (u+1) ≤ (splitSize t (finrank ℝ E)))))
  have r : 160*t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by
    refine (Nat.mul_le_mul_right _ (by omega : 160 ≤ t)).trans ?_
    rw [← pow_succ']
    exact split_power big a.rank (by omega)
  exact_mod_cast (show 8*(4*finrank ℝ (forbidden J K Q)+
    Fintype.card ({j // j ≠ i} × UnitIndex J K)) ≤ finrank ℝ E by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Input to the next order and the corresponding one-slot removal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

structure Tier (b : OrthonormalBasis D ℝ E) {l : Finset A}
    {U : A → Rot E} {J K : E →L[ℝ] E} (_a : Ready big n h l U J K)
    (u : ℕ) (ε : ℝ) : Prop where
  low : 3 ≤ u
  bound : u ≤ 159050
  room : t^((splitSize t (finrank ℝ E))+u+50) ≤ finrank ℝ E
  pos : 0 ≤ ε
  cap : tower t 225000*ε ≤ blockTrack t n h*tower t 318960
  prev : Reject b l U J K (t^(u+1)) (tower t 225000*ε)

variable {u : ℕ} {ε : ℝ}

theorem tier_removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (ord : Fintype.card I ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 318960) (tower t 318840)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (fun x => ⟪T,c x⟫)) ≤ 8*links b J K i (shadow q (fun x => ⟪T,c x⟫))
      + (tower t 159100)⁻¹ := by
  obtain ⟨pos,small,size,room⟩ := tier_space tier.bound a ord i rank
  let d := tails i D
  have move : InPlace b d l U (focusAt b c i T) ε := by
    intro V v
    unfold d
    rw [← focus_rotate, ← map_sub,LinearIsometryEquiv.norm_map]
    exact fix V v
  have w : ‖focusAt b c i T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨H,hH,e⟩ := tier_fit b d a tier.prev ((Fintype.card_subtype_le _).trans ord) tier.cap tier.pos
    (inserts_stable b d a.left a.right) (fun _ => inserts_orth b d)
    (tier_protected b d tier.bound a.units pos small big tier.room size) captures w move
  have z := (masked_estimate a.units good pos small room (focusAt b c i T) H hH).trans
    (add_le_add le_rfl e)
  rwa [show entries b i (focusAt b c i T) = fun x => ⟪T,c x⟫ from funext (entries_focus b c i T)] at z

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
