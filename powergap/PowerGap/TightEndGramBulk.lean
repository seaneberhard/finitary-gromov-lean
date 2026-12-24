/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndGramVacant
public import PowerGap.TightEndTierRemoval

/-! Operator norms of pair matrices when restricted to selected axes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The squared Hilbert–Schmidt norm charged to a pair is at most the rank fraction of its support. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Reindex the contraction tests by position and side. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Charges for internal and cross pairings involving a specified slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Row and column contributions at a nominated slot of the doubled matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Removal of one or two positions in a tested array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The generating function of an array indexed by subsets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! One geometric majorant for the accumulated fit error and the entire untested tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

def dust (H : ℕ) (S : Finset I) := (2:ℝ)^S.card*(2^H)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem dust_pos (H : ℕ) (S : Finset I) : 0 ≤ dust H S := by
  unfold dust
  positivity

omit [Fintype I] [DecidableEq I] in
theorem dust_low (S : Finset I) (h : u ≤ ((2:ℝ)^H)⁻¹) : u ≤ dust H S :=
  h.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

omit [Fintype I] [DecidableEq I] in
theorem dust_high (h : H ≤ S.card) : 1 ≤ dust H S := by
  rw [dust,← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) h

omit [DecidableEq I] in
theorem weight_dust (β : ℝ) (H : ℕ) :
    weight β (dust (I := I) H) = (2*β+1)^(Fintype.card I)*((2:ℝ)^H)⁻¹ := by
  classical
  have w := prod_add (fun _ => 2*β) (fun _ => (1:ℝ)) (univ : Finset I)
  have e : (univ : Finset I).powerset = univ := by ext; simp
  simp only [prod_const,card_univ,one_pow,mul_one,e] at w
  simp only [weight,dust,w,sum_mul,← mul_assoc,← mul_pow,mul_comm β 2]

omit [DecidableEq I] in
theorem weight_card (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (fun S => ((S.card:ℝ)+1)*f S) ≤ weight (2*β) f := by
  refine sum_le_sum fun S _ => ?_
  have y : (S.card:ℝ)+1 ≤ 2^S.card := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := S.card)))
  rw [mul_pow,mul_left_comm (β^_),mul_assoc]
  exact mul_le_mul_of_nonneg_right y (mul_nonneg (pow_nonneg p _) (h _))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Weighted deletion of one index and the corresponding sum over vacant indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

def down (u : I → Finset I → ℝ) (S : Finset I) := ∑ i ∈ S, u i (S.erase i)

def up (u : I → Finset I → ℝ) (B : Finset I) := ∑ i ∈ Bᶜ, u i B

theorem delete_weight (β : ℝ) (i : I) (f : Finset I → ℝ) :
    weight β (fun S => if i ∈ S then f (S.erase i) else 0) = β*weight β (omitOne i f) := by
  have h (s : Finset I) : omitOne i f s = if i ∉ s then f s else 0 := by
    simp only [omitOne,ite_not]
  simp only [weight,h,mul_ite,mul_zero,mul_sum,← sum_filter]
  refine sum_bij (fun S _ => S.erase i) (fun S _ => mem_filter.mpr
    ⟨mem_univ _,notMem_erase _ _⟩) ?_ ?_ ?_
  · intro S hS B hB e
    rw [← insert_erase (mem_filter.mp hS).2,e,insert_erase (mem_filter.mp hB).2]
  · intro B hB
    exact ⟨insert i B,mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩,
      erase_insert (mem_filter.mp hB).2⟩
  intro S hS
  have x := congrArg Finset.card (insert_erase (mem_filter.mp hS).2)
  rw [card_insert_of_notMem (notMem_erase _ _)] at x
  rw [← x,pow_succ']
  ring

theorem down_weight (β : ℝ) (u : I → Finset I → ℝ) :
    weight β (down u) = β*weight β (up u) := by
  have a : down u = fun S => ∑ i, if i ∈ S then u i (S.erase i) else 0 := by
    funext S
    simp [down]
  have b : up u = fun B => ∑ i, omitOne i (u i) B := by
    funext B
    have h (i) : omitOne i (u i) B = if i ∈ Bᶜ then u i B else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,h,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [a,b,weight_sum β (fun i S => if i ∈ S then u i (S.erase i) else 0),
    weight_sum β (fun i => omitOne i (u i)),mul_sum]
  exact sum_congr rfl fun i _ => delete_weight β i (u i)

theorem down_const (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (down (fun _ => f)) ≤ β*((Fintype.card I:ℝ)*weight β f) := by
  rw [down_weight,← weight_mul β (Fintype.card I) f]
  apply mul_le_mul_of_nonneg_left _ p
  apply weight_le p
  intro S
  simp only [up,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (h _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Disallow a repeated partner and exclude positions already kept after a double deletion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {β : ℝ}

def owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) :=
  if i ∈ insert j B then 0 else charge b J K q T B i j

theorem owed_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) : 0 ≤ owed b J K q T i j B := by
  unfold owed
  split
  · exact le_rfl
  exact charge_nonneg _ _ _ _ _ _ _ _

theorem down_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) :
    down (owed b J K q T i) = omitOne i (incident b J K q T i) := by
  funext B
  by_cases k : i ∈ B
  · rw [omitOne,ite_eq_left k,down]
    exact sum_eq_zero fun j hj => by rw [owed,insert_erase hj,ite_eq_left k]
  rw [omitOne,ite_eq_right k,down,incident]
  exact sum_congr rfl fun j hj => by rw [owed,insert_erase hj,ite_eq_right k]

theorem outside_erase (i : Vacant B) (f : I → ℝ) :
    ∑ j ∈ Bᶜ.erase i.val, f j = ∑ j ∈ univ.erase i, f j.val := by
  rw [sum_erase_eq_sub (mem_compl.mpr i.prop),sum_erase_eq_sub (mem_univ _)]
  rw [sum_subtype Bᶜ (p := fun j => j ∉ B) (by simp) f]

theorem up_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : Vacant B) :
    up (owed b J K q T i.val) B = ∑ j ∈ univ.erase i, charge b J K q T B i.val j.val := by
  rw [up,← outside_erase i (charge b J K q T B i.val),
    ← sum_erase_add _ _ (mem_compl.mpr i.prop)]
  simp only [owed,mem_insert,i.prop,or_false,ite_true,add_zero]
  exact sum_congr rfl fun j h => by rw [ite_eq_right (Ne.symm (mem_erase.mp h).1)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A simultaneous bound for the charges at one index, with a saving at a harmonic index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {β : ℝ}

def Fee (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (r : ℝ) :=
  ∀ B, up (owed b J K q T i) B ≤ r*pureCut q B T

def HarmAt (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (T : (I → D) → ℝ) (i : I) :=
  ∀ (j : I), j ≠ i → ∀ v x, traceAt (colours b J K v) i j T x = 0

theorem cut_neg (q : Finset D) (S : Finset I) (T : (I → D) → ℝ) :
    pureCut q S (-T) = pureCut q S T := by
  simp only [pureCut,mass,area,energy,pair,table,layout,Pi.neg_apply,mul_neg,neg_mul,neg_neg]

theorem clip_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (compress (clipped w (colours b J K v)) i j T)) :
    Fee b J K q T i (4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  intro B
  by_cases h : i ∈ B
  · have z : up (owed b J K q T i) B = 0 :=
      sum_eq_zero fun j _ => by rw [owed,ite_eq_left (mem_insert_of_mem h)]
    rw [z]
    exact mul_nonneg (by positivity) (cut_nonneg _ _ _)
  let a : Vacant B := ⟨i,h⟩
  have v (k : UnitIndex J K) :
      ∑ j ∈ univ.erase a,
        pureCut q B (compress (clipped q (colours b J K k)) i j.val T) ≤
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B T := by
    apply le_trans _ (vacant_frame q B T a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Frame constants for any distinguished index and for an index satisfying harmonicity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {β : ℝ}

theorem basic_fee [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ)
    (ord : Fintype.card I ≤ finrank ℝ E) (i : I) :
    Fee b J K q T i 16 := by
  have x := clip_fee (b := b) (q := q) (i := i) (T := T) s pos q
    (fun v => clip_one b s pos v q) (fun _ _ _ _ => rfl)
  have k : (Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr pos)]
    exact_mod_cast ord
  intro B
  apply (x B).trans
  apply mul_le_mul_of_nonneg_right _ (cut_nonneg _ _ _)
  have m := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) k) 2
  linarith only [m]

theorem harmonic_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) :
    Fee b J K q T i (4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos qᶜ (fun v => clip_area b s pos v qᶜ) ?_
  intro j hj B v
  rw [cancel_blocks s h v i j T (g j hj v),cut_neg]

theorem rule_sharp [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩



end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The generating function charges both deletions while paying for only one free position. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {β : ℝ}

def values (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) := pureCut q S T

theorem values_pos (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) :
    0 ≤ values q T S := cut_nonneg _ _ _

theorem weight_incident {r : ℝ} (p : 0 ≤ β) (h : Fee b J K q T i r) :
    weight β (omitOne i (incident b J K q T i)) ≤ β*(r*weight β (values q T)) := by
  rw [← down_owed,down_weight,← weight_mul β r]
  exact mul_le_mul_of_nonneg_left (weight_le p h) p

theorem weight_double {r : ℝ} (p : 0 ≤ β) (h : ∀ i, Fee b J K q T i r) :
    weight β (down (incident b J K q T)) ≤
      β*((Fintype.card I:ℝ)*(β*(r*weight β (values q T)))) := by
  rw [down_weight]
  apply mul_le_mul_of_nonneg_left _ p
  have w : up (incident b J K q T) = fun S => ∑ i, omitOne i (incident b J K q T i) S := by
    funext S
    have f (i) : omitOne i (incident b J K q T i) S =
        if i ∈ Sᶜ then incident b J K q T i S else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,f,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [w,weight_sum β (fun i => omitOne i (incident b J K q T i))]
  exact (sum_le_sum fun i _ => weight_incident p (h i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

theorem weight_faces (p : 0 ≤ β) (q : Finset D) (T : (I → D) → ℝ) :
    weight β (faces q T) ≤ β*((Fintype.card I:ℝ)*weight β (values q T)) :=
  by
    change weight β (down (fun _ => values q T)) ≤ _
    exact down_const (f := values q T) p (values_pos q T)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Average the local contraction estimate over its anchor. The factor counting possible partners then cancels exactly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {β : ℝ}

theorem sharp_rule [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩

theorem average_bulk [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (S : Finset I) :
    surplus (values q T) S ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S + dust H S := by
  have nn : 0 ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S := add_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => incident_pos _ _ _ _ _ _ _))
        (mul_nonneg (by positivity) (faces_pos _ _ _))
  by_cases k : S = ∅
  · rw [surplus,ite_eq_left k]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right k,values]
  by_cases m : S.card ≤ H
  · have h := sum_le_sum (s := S) fun i hi => sharp_rule s pos g m hi
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
    have z : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr k))
    refine le_trans ?_ (add_le_add le_rfl (dust_low S err))
    apply le_of_mul_le_mul_left _ z
    unfold down
    unfold faces at *
    linarith only [h]
  exact (cut_small q S norm).trans ((dust_high (le_of_not_ge m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
