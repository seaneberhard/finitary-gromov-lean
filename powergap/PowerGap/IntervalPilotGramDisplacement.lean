/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotGramTail
public import PowerGap.IntervalPilotTierFit
public import PowerGap.PilotPrelude

/-! Restrict all tail coordinates before projecting the first slot. No invariance assumption is made on the basis. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The error of an insertion approximation after screening every coordinate. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Dual estimates for the individual terms and the sum of squared tail norms. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The dual pairing with any synthesis is bounded by the sum of pair energies. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An estimate for the full masked tensor by all the contractions at one slot. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Room for the variable order of the doubled tests. -/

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

theorem tier_space {u : ℕ} (bound : u ≤ 9050) (a : Ready big n h l U J K)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Input to the next order and the corresponding one-slot removal. -/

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

structure Tier (b : OrthonormalBasis D ℝ E) {l : Finset A}
    {U : A → Rot E} {J K : E →L[ℝ] E} (_a : Ready big n h l U J K)
    (u : ℕ) (ε : ℝ) : Prop where
  low : 3 ≤ u
  bound : u ≤ 9050
  room : t^((splitSize t (finrank ℝ E))+u+50) ≤ finrank ℝ E
  pos : 0 ≤ ε
  cap : tower t 18500*ε ≤ blockTrack t n h*tower t 20760
  prev : Reject b l U J K (t^(u+1)) (tower t 18500*ε)

variable {u : ℕ} {ε : ℝ}

theorem tier_removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (ord : Fintype.card I ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 20760) (tower t 20640)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (fun x => ⟪T,c x⟫)) ≤ 8*links b J K i (shadow q (fun x => ⟪T,c x⟫))
      + (tower t 9100)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The product change of basis on the variables that are summed out is orthogonal. -/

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

def twinKernel (V : Rot E) (x y : I → D) : ℝ := ∏ i, ⟪V (b (x i)),b (y i)⟫

omit [FiniteDimensional ℝ E] in
theorem twin_delta (V : Rot E) (y z : I → D) :
    ∑ x, twinKernel b V x y * twinKernel b V x z = diag y z := by
  classical
  simp only [twinKernel,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ⟪V (b a),b (y i)⟫ * ⟪V (b a),b (z i)⟫),← diag_prod]
  refine prod_congr rfl fun i _ => ?_
  have h := (b.map V).sum_inner_mul_inner (b (y i)) (b (z i))
  rw [OrthonormalBasis.inner_eq_ite] at h
  exact (sum_congr rfl fun a _ => by
    rw [real_inner_comm _ (b (y i))]
    rfl).trans h

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_split (V : Rot E) (x y : (s → D) × ({k // k ∉ s} → D)) :
    twinKernel b V ((splitSet s D).symm x) ((splitSet s D).symm y) =
      twinKernel b V x.1 y.1 * twinKernel b V x.2 y.2 := by
  let e := splitSet s D
  have f (u) (k : s) : e.symm u k = u.1 k :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply u)) k
  have g (u) (k : {i // i ∉ s}) : e.symm u k = u.2 k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply u)) k
  change twinKernel b V (e.symm x) (e.symm y) = _
  unfold twinKernel
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  simp only [f,g]
  congr 2
  ext
  simp

omit [DecidableEq D] [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem twin_expand (V : Rot E) (x y : Twin s → D) :
    twinKernel b V x y =
      (twinKernel b V (twinEquiv s D x).1.1 (twinEquiv s D y).1.1 *
       twinKernel b V (twinEquiv s D x).1.2 (twinEquiv s D y).1.2) *
       ⟪V (b (twinEquiv s D x).2),b (twinEquiv s D y).2⟫ := by
  unfold twinKernel
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Orthogonal coordinates on a contracted factor disappear in a bilinear sum. -/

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

def twinApply (V : Rot E) (x : I → D) := ∑ y, twinKernel b V x y • v y

def twinShift (V : Rot E) (x : I → D) := V.symm (twinApply b v V x)

omit [FiniteDimensional ℝ E] in
theorem twin_bilinear (V : Rot E) {H : Type} [AddCommGroup H] [Module ℝ H]
    (w : (I → D) → (I → D) → H) :
    ∑ x, ∑ y, ∑ z, (twinKernel b V x y * twinKernel b V x z) • w y z = ∑ y, w y y := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [← sum_smul,twin_delta,diag,ite_smul,one_smul,zero_smul]
  simp

omit [FiniteDimensional ℝ E] in
theorem twin_paired (V : Rot E) (w : (I → D) → E) (a : E) :
    ∑ x, ⟪twinApply b v V x,a⟫ • twinApply b w V x = ∑ y, ⟪v y,a⟫ • w y := by
  simp only [twinApply,sum_inner,real_inner_smul_left,sum_smul]
  simp only [smul_sum,smul_smul]
  have h := twin_bilinear b V (fun y z => ⟪v y,a⟫ • w z)
  simp only [smul_smul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring_nf

omit [FiniteDimensional ℝ E] in
theorem twinShift_norm (V : Rot E) :
    ∑ x, ‖twinShift b v V x‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [twinShift,V.symm.norm_map,← real_inner_self_eq_norm_sq,twinApply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  have h := twin_bilinear b V (fun y z => ⟪v y,v z⟫)
  simp only [smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by rw [real_inner_comm (v z)]; ring

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Scalar coordinates of the inverse simultaneous action on all slots. -/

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

def turn (T : (I → D) → ℝ) (x : I → D) := ∑ y, twinKernel b V x y * T y

omit [FiniteDimensional ℝ E] in
theorem turn_dot (T U : (I → D) → ℝ) :
    ∑ x, turn b V T x * turn b V U x = ∑ y, T y * U y := by
  have m := twin_bilinear b V (fun y z => T y*U z)
  simp only [turn,sum_mul_sum,smul_eq_mul] at *
  refine Eq.trans ?_ m
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_energy (T : (I → D) → ℝ) : energy (turn b V T) = energy T := by
  simp only [energy,sq,turn_dot]

def rowTurn (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (u : Vacant s → D) :=
  ∑ y, twinKernel b V x y * layout s T y u

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem turn_layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) :
    layout s (turn b V T) x = turn b V (rowTurn b V s T x) := by
  funext u
  rw [layout,turn,turn,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [rowTurn,mul_sum,layout,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_pair (s : Finset I) (T : (I → D) → ℝ) (x y : s → D) :
    pair (layout s (turn b V T)) (layout s (turn b V T)) x y =
      ∑ u, ∑ v, (twinKernel b V x u*twinKernel b V y v) * pair (layout s T) (layout s T) u v := by
  rw [pair,turn_layout,turn_layout,turn_dot]
  simp only [rowTurn,pair,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use two copies of the selected slots to index a projected reduced matrix. -/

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

def mirror (R : (I → D) → (I → D) → ℝ) (x : I ⊕ I → D) :=
  R (x ∘ Sum.inl) (x ∘ Sum.inr)

omit [DecidableEq D] in
theorem mirror_energy (R : (I → D) → (I → D) → ℝ) :
    energy (mirror R) = area R := by
  rw [← gram_area]
  exact energy_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ (fun _ => rfl)

def doubled (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :=
  mirror (pair (table q s T) (table q s T))

theorem purity_eq_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T = energy (doubled q s T) :=
  (mirror_energy _).symm

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorL (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inl i) a) ∘ Sum.inl = update (x ∘ Sum.inl) i a ∧
    (update x (.inl i) a) ∘ Sum.inr = x ∘ Sum.inr := by
  constructor
  · funext j; by_cases h : j=i <;> simp [h]
  funext j; simp

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorR (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inr i) a) ∘ Sum.inl = x ∘ Sum.inl ∧
    (update x (.inr i) a) ∘ Sum.inr = update (x ∘ Sum.inr) i a := by
  constructor
  · funext j; simp
  funext j; by_cases h : j=i <;> simp [h]

omit [DecidableEq D] in
theorem compress_area [Nonempty D] {e : Z ≃ (D × D) × (A × B)}
    {S : Z → ℝ} (G : A → B → ℝ)
    (z : ∀ x : Z, S x = G (e x).2.1 (e x).2.2 / Fintype.card D) :
    energy S = area G := by
  rw [energy,← e.symm.sum_comp]
  simp only [z,Equiv.apply_symm_apply,Fintype.sum_prod_type,div_pow,← sum_div,
    sum_const,card_univ,nsmul_eq_mul]
  unfold area energy
  field_simp
  rw [Fintype.card_prod,Nat.cast_mul,sq,mul_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The unscreened reduced matrix is equivariant and its screening is the doubled array. -/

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

def reduced (s : Finset I) (T : (I → D) → ℝ) := mirror (pair (layout s T) (layout s T))

theorem reduced_shadow (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    shadow q (reduced s T) = doubled q s T := by
  funext x
  simp only [shadow,doubled,reduced,mirror,pair,table,mask,Fintype.prod_sum_type,mul_sum]
  exact sum_congr rfl fun z _ => by simp only [Function.comp_apply]; ring

omit [FiniteDimensional ℝ E] in
theorem turn_reduced (s : Finset I) (T : (I → D) → ℝ) :
    turn b V (reduced s T) = reduced s (turn b V T) := by
  let e := Equiv.sumArrowEquivProdArrow (↥s) (↥s) D
  funext x
  rw [turn,← e.symm.sum_comp,Fintype.sum_prod_type,reduced,reduced,mirror,turn_pair]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have ea : (e.symm (u,v)) ∘ Sum.inl = u :=
    congrArg Prod.fst (e.apply_symm_apply (u,v))
  have eb : (e.symm (u,v)) ∘ Sum.inr = v :=
    congrArg Prod.snd (e.apply_symm_apply (u,v))
  have t (a c : s ⊕ s → D) : twinKernel b V a c =
      twinKernel b V (a ∘ Sum.inl) (c ∘ Sum.inl) *
      twinKernel b V (a ∘ Sum.inr) (c ∘ Sum.inr) := by
    rw [twinKernel,Fintype.prod_sum_type]
    rfl
  rw [t,mirror,ea,eb]

omit [DecidableEq D] in
theorem reduced_small {T : (I → D) → ℝ} (hq : energy T ≤ 1) (s : Finset I) :
    energy (reduced s T) ≤ 1 := by
  rw [reduced,mirror_energy]
  refine (mass_le _).trans ?_
  rw [area_layout]
  exact (_root_.sq_le (ep T) hq).trans hq

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The Gram map has Lipschitz constant two on the unit ball for the Frobenius norm. -/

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


theorem pair_distance (T : A → C → ℝ) (U : B → C → ℝ) :
    area (pair T U) ≤ area T * area U := by
  unfold area
  rw [sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (T i) (U j)

theorem mass_distance {T U : A → C → ℝ} (h : area T ≤ 1) (g : area U ≤ 1) :
    area (fun i j => pair T T i j - pair U U i j) ≤ 4*area (fun i j => T i j-U i j) := by
  let X := fun i j => T i j - U i j
  have e (i j) : pair T T i j - pair U U i j = pair T X i j + pair X U i j := by
    simp only [X,pair,mul_sub,sub_mul,sum_sub_distrib]
    ring
  have d : area (fun i j => pair T T i j - pair U U i j) ≤
      2*area (pair T X) + 2*area (pair X U) := by
    simp only [area,energy,mul_sum,← sum_add_distrib,e]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      by linarith only [sq_nonneg (pair T X i j - pair X U i j)]
  have a := (pair_distance T X).trans (mul_le_of_le_one_left (ap _) h)
  have b := (pair_distance X U).trans (mul_le_of_le_one_right (ap _) g)
  change _ ≤ 4*area X
  linarith only [a,b,d]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Displacement of the reduced matrix under the simultaneous action. -/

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

omit [FiniteDimensional ℝ E] in
theorem reduced_motion {T : (I → D) → ℝ} (norm : energy T ≤ 1) (s : Finset I) :
    energy (fun x => reduced s T x - turn b V (reduced s T) x) ≤
      4*energy (fun x => T x - turn b V T x) := by
  rw [turn_reduced]
  let R := layout s T
  let S := layout s (turn b V T)
  have g : (fun x => reduced s T x - reduced s (turn b V T) x) =
      mirror (fun i j => pair R R i j - pair S S i j) := rfl
  rw [g,mirror_energy,← area_layout s (fun x => T x - turn b V T x)]
  exact mass_distance (T := R) (U := S) ((area_layout _ _).le.trans norm)
    ((area_layout _ _).le.trans ((turn_energy _ _ _).le.trans norm))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
