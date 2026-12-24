/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CompactPhaseAverage
public import PowerGap.CompactSliceComplex
public import PowerGap.CompactSliceFourth
public import PowerGap.CompactSummandActions
public import PowerGap.PilotPrelude

/-! Two extra conjugating letters suffice to control every sampled commutator and its conjugates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

def ConjugateFit (S : Finset (Rot E)) (J K : E →L[ℝ] E) (Q : Submodule ℝ E)
    (Y : Rot E) (h w : ℝ) : Prop :=
  ∀ V ∈ S^2, ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J (V⁻¹*Y*V) u h w

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.base (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h w := by
  simpa only [inv_one,one_mul,mul_one] using f 1 (one_mem_pow one)

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.orbit (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S) : SliceOrbit J K Q μ Y h w := by
  intro r hr
  apply f
  rw [sq]
  simpa using mul_mem_mul (short r hr) one

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem pulse_conjugate (Y U V Z : Rot E) :
    Z⁻¹*pulse Y U V*Z = pulse Y (U*Z) (V*Z) := by
  unfold pulse
  group

theorem ConjugateFit.small (f : ConjugateFit S J K Q Y h w)
    (s : ScalarList J K) (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    SliceNorm (forbidden J K Q)ᗮ (offset (Z⁻¹*pulse Y U V*Z)) (4*h*w) := by
  rw [pulse_conjugate]
  obtain ⟨_,a⟩ := f (U*Z) (by rw [sq]; exact mul_mem_mul u z)
  obtain ⟨_,c⟩ := f (V*Z) (by rw [sq]; exact mul_mem_mul v z)
  exact (a.commutator s c).2

omit [FiniteDimensional ℝ E] in
theorem pulse_short (one : 1 ∈ S) (sym : S⁻¹ = S) (yn : Y ∈ S^n) {N : ℕ} (len : n+2 ≤ N)
    (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    Z⁻¹*pulse Y U V*Z ∈ S^(16*N) := by
  rw [pulse_conjugate]
  have yy : Y ∈ S^N := pow_subset_pow_right one (by omega : n ≤ N) yn
  have g {W : Rot E} (a : W ∈ S) : W*Z ∈ S^N := by
    have x : W*Z ∈ S^2 := by rw [sq]; exact mul_mem_mul a z
    exact pow_subset_pow_right one (by omega : 2 ≤ N) x
  exact pulse_word one sym yy (g u) (g v)

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! Quantitative hypotheses ensuring that the binary product test applies to a detected direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

structure SliceRoom (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b ε δ q : ℝ) : Prop where
  small : h ≤ 1/4
  positive : 0 < ζ
  precision : 18*h*(26*ζ)^2 ≤ q
  price : b*q ≤ ζ^2
  gram : 8*(dR E)^6*(tower t 331810)⁻¹ ≤ q^2
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  moment : dR E^8*(tower t 331810)⁻¹ ≤ ε^2
  tolerance : 0 ≤ δ
  digits : δ+2*((k*m:ℕ)*(4*h*(26*ζ)))^2 ≤ ε
  entry : √(dR E)*(2*ε) ≤ q

variable [Nontrivial E]

theorem SliceRoom.pair (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ) (u : U ∈ S) (v : V ∈ S) :
    OnPairs J K Q (offset (pulse Y U V)) q := by
  obtain ⟨_,g⟩ := f.base one
  have h₁ := (norm_nonneg _).trans g.bound
  have z := a.positive
  have norm := (pulse_bounds g.bound U V).1
  have ep := (le_trans (add_nonneg a.tolerance
    (mul_nonneg (by norm_num) (sq_nonneg _))) a.digits)
  have fee := a.slots
  have w := relative_slice_rigidity (P := (forbidden J K Q)ᗮ)
    (U := pulse Y U V) p.moment p.order p.scalar a.plane
    (by rwa [orthogonal_orthogonal]) a.moment ep (one_mem_pow one) cap a.tolerance
    (fun r hr => pulse_short one sym yn len u v (short r hr))
    (fun r hr => f.small p.scalar u v (short r hr))
    (norm.trans (by nlinarith only [h₁,a.small])) (by positivity) a.digits
  exact fun x y d => (w x y d).trans a.entry

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! The two errors and the product separation fit simultaneously at relative precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {b x y δ ζ : ℝ}

theorem slice_precision (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1) (x : ℝ) :
    18*h*(26*x)^2 ≤ x^2/b := by
  have pb : 0 < b := by linarith only [lo]
  have i : (12168:ℝ) ≤ b^3 := (by norm_num : (12168:ℝ) ≤ 32^3).trans
    (pow_le_pow_left₀ (by norm_num) lo 3)
  rw [le_div_iff₀ pb]
  calc
    _ = (h*b*x^2)*12168 := by ring
    _ ≤ (h*b*x^2)*b^3 := mul_le_mul_of_nonneg_left i (by positivity)
    _ = h*b^4*x^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) limit

theorem slice_digit_room (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1)
    (y₀ : 0 ≤ y) (cost : y ≤ b) (tiny : 2*δ*b^2 ≤ x^2) :
    δ+2*(y*(4*h*(26*x)))^2 ≤ x^2/b^2 := by
  have pb : 0 < b := by linarith only [lo]
  have i : (208:ℝ) ≤ b^2 := (by norm_num : (208:ℝ) ≤ 32^2).trans
    (pow_le_pow_left₀ (by norm_num) lo 2)
  have l : 208*y*h*b ≤ 1 := by
    refine le_trans ?_ limit
    have k := mul_le_mul_of_nonneg_right (mul_le_mul i cost y₀ (sq_nonneg _))
      (show 0 ≤ h*b by positivity)
    convert k using 1 <;> ring
  have m := mul_le_of_le_one_left (sq_nonneg x)
    ((pow_le_pow_left₀ (by positivity) l 2).trans_eq (one_pow 2))
  rw [le_div_iff₀ (by positivity : 0 < b^2)]
  linarith only [m,tiny]

theorem slice_entry_cost {d : ℝ} (p : 0 ≤ d) (lo : 0 < b) (dim : 4*d ≤ b^2) (x : ℝ) :
    √d*(2*(x^2/b^2)) ≤ x^2/b := by
  have a : √d*2 ≤ b := le_of_sq_le_sq (by
    rw [mul_pow,Real.sq_sqrt p]; linarith only [dim]) lo.le
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x^2/b^2)).trans_eq ?_
  field_simp

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! A uniform choice of tolerances for all larger transverse displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

structure SliceLimit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b δ : ℝ) : Prop where
  pos : 0 ≤ h
  low : 32 ≤ b
  dim : 4*dR E ≤ b^2
  size : (↑(k*m):ℝ) ≤ b
  limit : h*b^4 ≤ 1
  test : 0 < ζ
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  gram : 8*(dR E)^6*(tower t 331810)⁻¹*b^2 ≤ ζ^4
  moment : dR E^8*(tower t 331810)⁻¹*b^4 ≤ ζ^4
  tolerance : 0 ≤ δ
  resolution : 2*δ*b^2 ≤ ζ^2

theorem SliceLimit.valid (s : SliceLimit E Q J K t n k m h ζ b δ)
    (a : ℝ) (p : ζ ≤ a) : ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q := by
  have u := s.pos
  have i : 0 < b := lt_of_lt_of_le (by norm_num) s.low
  have j := s.test.trans_le p
  have g := pow_le_pow_left₀ s.test.le p 4
  refine ⟨a^2/b^2,a^2/b,?_,j,slice_precision u s.low s.limit _,?_,?_,
    s.plane,s.slots,?_,s.tolerance,
    slice_digit_room u s.low s.limit (by positivity) s.size
      (s.resolution.trans (pow_le_pow_left₀ s.test.le p 2)),
    slice_entry_cost (dR_nonneg E) i s.dim _⟩
  · have b₁ : 4 ≤ b^4 := (by norm_num : (4:ℝ) ≤ 32^4).trans
      (pow_le_pow_left₀ (by norm_num) s.low 4)
    linarith only [s.limit,mul_le_mul_of_nonneg_left b₁ u]
  · field_simp; exact le_rfl
  · rw [div_pow,le_div_iff₀ (by positivity : 0 < b^2),← pow_mul,show (2:ℕ)*2=4 by decide]
    exact s.gram.trans g
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (b^2)^2),← pow_mul,← pow_mul,
    show (2:ℕ)*2=4 by decide]
  exact s.moment.trans g

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! An off-line column cannot dominate all its conjugates when the packing estimate is strong enough. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E]

theorem SliceRoom.excludes (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (eq : ‖offLine J K (offset Y) x‖ = ζ) : False := by
  obtain ⟨_,g⟩ := f.base one
  have z := a.positive
  have h₀ : 0 < h := z.trans_le (eq.symm.le.trans ((offLine_norm _ _ _ u).trans g.bound))
  have r : 0 < q := lt_of_lt_of_le (by positivity) a.precision
  have y := relative_fourth p.scalar l u g (a.small.trans (by norm_num)) (f.orbit one short)
    (by positivity) a.precision (by rw [eq]; linarith only [z])
    p.moment p.order p.dim a.gram
    (fun i hi j hj => a.pair p one sym f short yn len cap (short i hi) (short j hj))
  rw [eq] at y
  have b₁ := p.base
  have k₁ := pow_le_pow_left₀ (show 0 ≤ b*q from mul_nonneg (by linarith only [b₁]) r.le)
    a.price 2
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide] at k₁
  have k₂ := mul_lt_mul_of_pos_right p.large (pow_pos r 2)
  have z₀ : 0 ≤ (finrank ℝ E:ℝ)*(((finrank ℝ E:ℝ)^2+1)^4)*q^2 := by positivity
  linarith only [k₁,k₂,y,z₀]

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! A finite doubling argument chooses a conjugate with large relative displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E] {N : ℕ}

theorem slice_iteration (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (valid : ∀ a ≥ ζ, ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q)
    (len : L+4*j+2 ≤ N) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (lo : ζ ≤ ‖offLine J K (offset Y) x‖)
    (rise : h < 2^j*‖offLine J K (offset Y) x‖) : False := by
  induction j generalizing L Y x with
  | zero =>
    rw [pow_zero,one_mul] at rise
    exact rise.not_ge ((offLine_norm _ _ _ u).trans bound)
  | succ j ih =>
    let a := ‖offLine J K (offset Y) x‖
    obtain ⟨ε,q,g⟩ := valid a lo
    refine g.excludes p one sym ?_ short yn (by omega : L+2 ≤ N) cap l u rfl
    intro V v
    have vo : V⁻¹*Y*V ∈ S^(L+4) := by
      have i := mul_mem_mul (mul_mem_mul (word_inv sym v) yn) v
      rw [← pow_add,← pow_add,show 2+L+2 = L+4 by omega] at i
      exact i
    have b₁ : ‖offset (V⁻¹*Y*V)‖ ≤ h := by
      rw [offset,shift_back]
      exact (back_bound _ _).trans bound
    have test : GoodColumns J K Q (offset (V⁻¹*Y*V)) (2*a) := by
      intro y m v₁
      by_contra! bad
      have i : a ≤ 2*a := by unfold a; linarith only [norm_nonneg (offLine J K (offset Y) x)]
      refine ih (by omega : L+4+4*j+2 ≤ N) vo b₁ m v₁ (lo.trans (i.trans bad.le)) ?_
      rw [pow_succ,mul_assoc] at rise
      exact rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity))
    have dim := p.dim
    rw [show 26*a = 13*(2*a) by ring]
    exact test.fit_rotation p.scalar (by unfold a; positivity) (by omega) b₁ (central _ _ vo)

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! A uniform scalar estimate on a fixed large subspace for all short rotations close to the identity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E] {N : ℕ}

theorem PulseData.relative_control (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    GoodColumns J K Q (offset Y) ζ := by
  intro x f u
  by_contra! bad
  exact slice_iteration p one sym short central cap a.valid len yn bound f u bad.le
    (rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity)))

theorem PulseData.relative_fit (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h (13*ζ) := by
  have f := p.relative_control a one sym short central cap len rise yn bound
  have g := p.dim
  exact f.fit_rotation p.scalar a.test.le (by omega) bound (central _ _ yn)

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! A polynomial base suffices for the restricted commutator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

theorem slice_base (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 18000000)^2 := by
  have u : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr dim
  have w : (d:ℝ)^2+1 ≤ power t 6000003 := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
    rw [sq (power _ _),power_mul] at e
    linarith only [e,power_one big 6000002,
      power_gain big (by decide : 6000002 < 6000003) (by norm_num : (2:ℝ) ≤ 6000001)]
  have v : 52*((d:ℝ)^2+1)^4+2 ≤ power t 24000013 := by
    have f := pow_le_pow_left₀ (by positivity) w 4
    rw [show (4:ℕ) = 2*2 by decide,pow_mul (power _ _),sq (power _ _),
      power_mul,sq (power _ _),power_mul] at f
    change ((d:ℝ)^2+1)^4 ≤ power t 24000012 at f
    linarith only [f,power_one big 24000012,
      power_gain big (by decide : 24000012 < 24000013) (by norm_num : (54:ℝ) ≤ 6000001)]
  refine (mul_le_mul u v (by positivity) (power_pos big _).le).trans_lt ?_
  rw [power_mul,sq,power_mul]
  have e := power_gain big (by decide : 27000014 < 36000000)
    (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [e,power_pos big 27000014]

theorem Design.slice_data (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K) :
    PulseData law t Q J K (power t 18000000) := by
  have g := d.pulse_data scale p
  exact ⟨p.units,d.moments,g.order,g.dim,
    le_trans (by norm_num) (power_big big _ (by decide)),slice_base big p.dim⟩

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! The exceptional directions leave enough space for the binary digits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

omit [DecidableEq (Rot E)] in
theorem slice_slots (big : 6000001 ≤ t) (scale : BlockScale t (finrank ℝ E) e)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) (J K : E →L[ℝ] E) :
    2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ (t^(e-2))^2 := by
  have lo := scale.lo
  have room := scale.remaining
  have w : finrank ℝ (forbidden J K Q)*finrank ℝ E ≤ 4*digitRank t e := by
    refine (Nat.mul_le_mul ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ rank))
      scale.upto).trans ?_
    rw [Nat.mul_assoc,← pow_add,digitRank]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← pow_mul]
  refine (show 2*(digitRank t e+2*finrank ℝ (forbidden J K Q)*finrank ℝ E)
    ≤ 18*digitRank t e by rw [Nat.mul_assoc 2]; omega).trans ?_
  refine (Nat.mul_le_mul_right _ (by omega : 18 ≤ t)).trans ?_
  rw [digitRank,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem slice_size (big : 6000001 ≤ t) (hi : e ≤ 3000001) :
    (↑(digitRank t e*2):ℝ) ≤ power t 18000000 := by
  apply Nat.cast_le.mpr
  rw [digitRank,mul_comm]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! Packing with two digits in high dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_digit_window (big : 6000001 ≤ t) (e q j : ℕ) :
    orbitLength t q j * (16*(16^(t^330785))) * (digitRank t e*2) ≤ pulseLength t e q j := by
  have h : 2 ≤ digitBase t e := by
    unfold digitBase
    apply le_self_pow₀ (by decide)
    exact (pow_pos (by omega : 0 < t) _).ne'
  unfold pulseLength
  rw [pow_succ' 16 (t^330885)]
  have b : (16:ℕ)^(t^330785) ≤ 16^(t^330885) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ h)
  rw [show ∀ a b : ℕ, 3*(a*(2*b)) = 6*(b*a) by intros; ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))

theorem Design.slice_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5456015 ≤ 2*e) (step : j ≤ t^331650) :
    SmallPacking (((relatives S R)^orbitLength t q j)^(16*(16^(t^330785))))
      (digitRank t e) 2 (tower t 331910)⁻¹ := by
  intro F u f
  rw [← pow_mul (relatives S R),← pow_mul] at u
  have w := u.trans (pow_subset_pow_right (Ready.has_one p) (slice_digit_window big e q j))
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big (reserveLevel p scale) scale.hi d.length step) F w ?_) ?_
  · intro V v W w ne
    exact (pulse_width big (reserveLevel p scale) scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)
  rw [digitRank]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! The binary packing hypotheses in a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem Design.slice_limit (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (hp : 0 ≤ h) (hs : h*(power t 18000000)^4 ≤ 1) :
    SliceLimit E Q J K t (t^(e-2)) (digitRank t e) 2 h
      (tower t 331710)⁻¹ (power t 18000000) (tower t 331910)⁻¹ := by
  obtain ⟨a,b,c⟩ := slice_uncertainty big (dR_nonneg E) (strong_dim big p.dim _ (by decide))
  exact ⟨hp,(d.slice_data scale p).base,slice_dimension big p.dim,slice_size big scale.hi,hs,
    inv_pos.mpr (tower_pos _ _),(digit_dimensions big scale d.rank).1,
    slice_slots big scale d.rank _ _,a,b,inv_nonneg.mpr (tower_pos _ _).le,c⟩

theorem slice_horizon (big : 6000001 ≤ t) :
    1+4*(t^331710)+2 ≤ 16^(t^330785) := by
  have a : t^331710 ≤ (2:ℕ)^(t^3) := by
    have u := polynomial_le_tower big (by decide : 331710 ≤ 10000000) 3 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^331710 := one_le_pow₀ (by omega)
  refine (show 1+4*(t^331710)+2 ≤ 8*(2:ℕ)^(t^3) by omega).trans ?_
  refine (Nat.mul_le_mul (show 8 ≤ (2:ℕ)^3 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 3 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 330785) (by decide : 3 < 330785)

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! Every sufficiently small word is close to a scalar off the exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_span_bound (big : 6000001 ≤ t) :
    32*(2^(t^330755)+2^(t^330755)+1)+4*t^331710+2 ≤ 16^(t^330785) := by
  have a : t^331710 ≤ (2:ℕ)^(t^330755) := by
    have u := polynomial_le_tower big (by decide : 331710 ≤ 10000000) 330755 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^331710 := one_le_pow₀ (by omega)
  refine le_trans (b := 128*(2:ℕ)^(t^330755)) (by omega) ?_
  refine (Nat.mul_le_mul (show 128 ≤ (2:ℕ)^7 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 7 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 330785) (by decide : 330755 < 330785)

theorem Design.slice_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5456015 ≤ 2*e) (step : j ≤ t^331650)
    {L : ℕ} (size : L+4*t^331710+2 ≤ 16^(t^330785))
    (w : Y ∈ ((relatives S R)^orbitLength t q j)^L)
    (limit : ‖offset Y‖*(power t 18000000)^4 ≤ 1) :
    ∃ u : ℂ, SliceNorm (forbidden J K Q)ᗮ (op Y-scaleMatrix J u)
      (13*(tower t 331710)⁻¹) := by
  let := Ready.nontrivial p
  have a := d.slice_data scale p
  have b := d.slice_limit scale p (norm_nonneg _) limit
  have hn : ‖offset Y‖ < 1 := by
    have v : (2:ℝ) ≤ (power t 18000000)^4 :=
      (le_trans (by norm_num) a.base).trans
        (le_self_pow₀ (le_trans (by norm_num) a.base) (by decide))
    linarith only [limit,mul_le_mul_of_nonneg_left v (norm_nonneg (offset Y))]
  have rise : ‖offset Y‖ < 2^(t^331710)*(tower t 331710)⁻¹ := by
    rw [show (2:ℝ)^(t^331710) = tower t 331710 from rfl,
      mul_inv_cancel₀ (tower_pos _ _).ne']
    exact hn
  have short : ∀ r ∈ law.atoms, r.2 ∈ (relatives S R)^orbitLength t q j := by
    intro r hr
    have c := orbit_poly big q j 1 (by decide)
    rw [pow_one] at c
    have u := Nat.mul_le_mul_right (q+1) (show 2 ≤ t by omega)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hr)
  have f : ∀ k, ∀ U ∈ ((relatives S R)^orbitLength t q j)^k, Commute J (op U) := by
    intro k U u
    rw [← pow_mul] at u
    exact word_central p.left u
  obtain ⟨u,y⟩ := a.relative_fit (Y:=Y) (L:=L)
    (S:=(relatives S R)^orbitLength t q j) (j:=t^331710) (N:=16^(t^330785)) b (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) short f (d.slice_cap scale p high step)
    size rise w le_rfl
  refine ⟨1+u,?_⟩
  have add : op Y-scaleMatrix J (1+u) = offset Y-scaleMatrix J u := by
    simp only [scaleMatrix,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add,add_smul,one_smul,offset]
    abel
  rw [add]
  exact y.action

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! Conjugates of short words use the same comparison window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem slice_offset_shift (U V : Rot E) :
    ‖offset (U⁻¹*V*U)‖ ≤ ‖offset V‖ := by
  have e : offset (U⁻¹*V*U) = op U⁻¹*offset V*op U := by
    rw [offset,offset,mul_sub,sub_mul,mul_one,← map_mul op U⁻¹ U,inv_mul_cancel,map_one,
      map_mul,map_mul]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) (norm_op U) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_op _)

variable {D F : Finset (Rot E)} {m L r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem slice_conj_charge (one : 1 ∈ D) (sym : D⁻¹ = D) (sub : F ⊆ D^r)
    (le : L ≤ m) (u : U ∈ F^L) (v : V ∈ F) :
    U⁻¹*V*U ∈ D^(r*(m+m+1)) := by
  have a : U ∈ D^(r*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (one_mem_pow one) le (pow_subset_pow_left sub u)
  rw [show r*(m+m+1) = r*m+r+r*m by ring,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (word_inv sym a) (sub v)) a

omit [FiniteDimensional ℝ E] [Finite I] in
theorem slice_central (p : Central S R J)
    (sub : D ⊆ ((relatives S R)^L)^r) (u : U ∈ D^m) :
    Commute J (op U) := by
  have h := pow_subset_pow_left sub u
  rw [← pow_mul (relatives S R),← pow_mul] at h
  exact word_central p h

end Sketch
end BGT.Gap.Power.Rotations.Compact
end

/-! A common test vector fixes the scalar on all rotations in a conjugacy orbit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Compact
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem line_of_scale (J K : E →L[ℝ] E) (u : ℂ) : LineScalar J K (scaleMatrix J u) :=
  ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

omit [Nontrivial E] in
theorem NearOn.compare_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    ‖scaleMatrix J v-scaleMatrix J u‖ ≤ 2*w := by
  obtain ⟨P,b,y⟩ := p
  obtain ⟨x,e,n⟩ := perp_unit ((add_rank_bound P Q).trans_lt
    ((Nat.add_le_add_right b _).trans_lt dim))
  have d := y x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) e)
  have t := f.unit (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) e) n
  refine (LineScalar.norm_at a ((line_of_scale J K v).sub (line_of_scale J K u)) n).trans ?_
  rw [sub_apply,op_apply,norm_sub_rev] at t
  rw [n,mul_one] at d
  rw [sub_apply,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add t d)

omit [Nontrivial E] in
theorem NearOn.align_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    SliceNorm Qᗮ (op U-scaleMatrix J u) (3*w) := by
  have e := f.add (SliceNorm.bound Qᗮ (p.compare_scale f a dim))
  rwa [sub_add_sub_cancel,show w+2*w=3*w by ring] at e

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem SliceFit.shift (p : SliceFit P J U u h w) :
    SliceNorm P (op U-scaleMatrix J (1+u)) w := by
  have e : scaleMatrix J (1+u) = 1+scaleMatrix J u := by
    simp [scaleMatrix,add_smul,add_assoc]
  rw [e,← sub_sub]
  exact p.action

end Sketch
end BGT.Gap.Power.Rotations.Compact
end
