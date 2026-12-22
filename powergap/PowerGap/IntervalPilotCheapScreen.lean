/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotCircleKernel
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.IntervalPilotMixedDiagonal
public import PowerGap.IntervalPilotSymmetricDegree
public import PowerGap.PilotPrelude

/-! An orthogonal map commuting with a complex structure gives a list of unit phases realizing every normalized moment. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

abbrev Axis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

abbrev Labels (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Axis E × Bool

theorem labels_card (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Fintype.card (Labels E) = finrank ℝ E * 2 := by simp [Labels,Axis]

structure Phases (J : E →L[ℝ] E) (V : Rot E) (z : Labels E → ℂ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  power : ∀ k : ℕ, ∑ i, (z i)^k = Fintype.card (Labels E) * rotTrace J (V^k)

variable [Nontrivial E]

theorem tau_axes (d : OrthonormalBasis (Axis E) ℝ E) (X : E →L[ℝ] E) :
    (finrank ℝ E : ℝ) * tau X = ∑ i, ⟪X (d i),d i⟫ := by
  rw [tau_eq,realTr_basis d]
  exact mul_inv_cancel_left₀ dR_pos.ne' _

theorem rot_axes (d : OrthonormalBasis (Axis E) ℝ E) (V : Rot E) (J : E →L[ℝ] E) :
    Fintype.card (Labels E) * rotTrace J V =
      ∑ i, (2:ℂ)*⟨⟪op V (d i),d i⟫,⟪op V (d i),J (d i)⟫⟩ := by
  rw [labels_card,rotTrace,ctau,← mul_sum,Nat.cast_mul,mul_comm (finrank ℝ E : ℂ),
    mul_assoc,Nat.cast_ofNat]
  congr 1
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero,tau_axes d]
  simp only [Complex.im_sum,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    add_zero,tau_axes d,mul_apply_eq_comp,adjoint_inner_left]

theorem imaginary_list (s : ScalarList J K) (a : Commute J (op V)) (nj : J ≠ 0) :
    ∃ z, Phases J V z := by
  have j := (scalar_cases s).1.resolve_left nj
  obtain ⟨d,w,g⟩ := phase_axes j a
  refine ⟨fun b => w b.1,fun b => complex_unit j (d.orthonormal.1 b.1) (g _),?_⟩
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  refine sum_congr rfl ?_
  intro i _
  rw [complex_power s nj a (g i) k,first_axis j (d.orthonormal.1 i),
    second_axis j (d.orthonormal.1 i)]
  simp [two_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Relative power traces have precisely the required real polynomial row degree. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {I : Type} {f : I → Rot E} {W : Submodule ℝ (I → ℝ)}

theorem power_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (x y : E) : (fun i => ⟪op ((f i)^n) x,y⟫) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero,map_one,one_apply_eq_self]
    simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using
      ((1 : Submodule ℝ (I → ℝ)).smul_mem ⟪x,y⟫
        (Submodule.one_le.mp (le_refl (1 : Submodule ℝ (I → ℝ)))))
  | succ n ih =>
    have eq : (fun i => ⟪op ((f i)^(n+1)) x,y⟫) =
        ∑ j, (fun i => ⟪op (f i) x,d j⟫) * (fun i => ⟪op ((f i)^n) (d j),y⟫) := by
      ext i
      rw [Finset.sum_apply,pow_succ,map_mul,mul_apply_eq_comp,← adjoint_inner_right,
        ← d.sum_inner_mul_inner]
      simp only [Pi.mul_apply,adjoint_inner_right]
    rw [eq,pow_succ']
    exact (W*W^n).sum_mem (fun j _ => Submodule.mul_mem_mul (rows x (d j)) (ih (d j) y))

theorem tau_row (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (X : E →L[ℝ] E) : (fun i => tau (X * op ((f i)^n))) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  have eq : (fun i => tau (X * op ((f i)^n))) =
      (dR E)⁻¹ • ∑ j, (fun i => ⟪op ((f i)^n) (d j),adjoint X (d j)⟫) := by
    ext i
    rw [tau_eq,realTr_basis d,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    simp only [mul_apply_eq_comp,adjoint_inner_right]
  rw [eq]
  exact (W^n).smul_mem _ ((W^n).sum_mem fun _ _ => power_row rows n _ _)

theorem trace_degree (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (n : ℕ) (J : E →L[ℝ] E) : Degree W n (fun i => rotTrace J ((f i)^n)) := by
  refine ⟨?_,tau_row rows n (adjoint J)⟩
  simpa only [one_mul,rotTrace,ctau] using tau_row rows n 1

theorem relative_powers (unit : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) {z : I → Labels E → ℂ} (v : ∀ i, Phases J (g⁻¹ * f i) (z i)) :
    PowerSums W z := by
  have e (x y : E) : (fun i => ⟪op (g⁻¹*f i) x,y⟫) ∈ W := by
    have w (i : I) : ⟪op (g⁻¹*f i) x,y⟫ = ⟪op (f i) x,op g y⟫ := by
      rw [map_mul,← adjoint_inner_left,counit]
      rfl
    simp_rw [w]
    exact rows x (op g y)
  refine ⟨unit,fun i => (v i).unit,?_⟩
  intro n
  simp_rw [(v _).power n]
  exact (trace_degree (f := fun i => g⁻¹*f i) e n J).scale _

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Without a complex structure each cosine is represented by a conjugate pair. No choice of eigenvalue labels is required to vary continuously. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

def phase (x : ℝ) : ℂ := ⟨x,Real.sqrt (1-x^2)⟩

theorem phase_unit {x : ℝ} (h : |x| ≤ 1) : ‖phase x‖ = 1 := by
  have e : (phase x).re^2 + (phase x).im^2 = 1 := by
    change x^2 + Real.sqrt (1-x^2)^2 = 1
    rw [Real.sq_sqrt (by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2])]
    ring
  have a : ‖phase x‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq,e]
  nlinarith only [a,norm_nonneg (phase x)]

theorem add_bar (z : ℂ) : z + conj z = 2 * (z.re:ℂ) := by
  apply Complex.ext <;> simp
  ring

theorem power_re (u : ‖z‖ = 1) (k : ℕ) : (z^k).re = turnCos k z.re := by
  induction k using Nat.twoStepInduction with
  | zero => simp [turnCos]
  | one => simp [turnCos]
  | more k a b =>
    have g : z^(k+2) = 2 * (z.re:ℂ)*z^(k+1) - z^k := by
      rw [← add_bar,add_mul,← pow_succ',pow_succ' z k,← mul_assoc (conj z),
        mul_comm (conj z),self u,one_mul,add_sub_cancel_right]
    rw [g,turnCos,Complex.sub_re,Complex.mul_re]
    simp [a,b]

theorem cos_inner (V : Rot E) (x : E) : ⟪cosOp V x,x⟫ = ⟪op V x,x⟫ := by
  rw [cosOp,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    show op V⁻¹ = adjoint (op V) from (counit V).symm,adjoint_inner_left,
    real_inner_comm (op V x)]
  ring

variable [Nontrivial E]

theorem real_list (V : Rot E) : ∃ z, Phases 0 V z := by
  obtain ⟨d,r,h⟩ := exists_diagonal (cosOp_symm V)
  let w := fun i => phase (r i)
  have u (i) : ‖w i‖ = 1 := phase_unit (cosOp_unit h i)
  refine ⟨fun b => if b.2 then w b.1 else conj (w b.1),?_,?_⟩
  · intro b
    split_ifs <;> simp [u]
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  apply sum_congr rfl
  intro i _
  have e : ⟪op (V^k) (d i),d i⟫ = turnCos k (w i).re := by
    rw [← cos_inner,cosOp_eval h,real_inner_smul_left,real_inner_self_eq_norm_sq,
      d.orthonormal.1 i,one_pow,mul_one]
    rfl
  rw [e,← power_re (u i)]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    ← map_pow,add_bar,zero_apply,inner_zero_right]
  rfl

theorem phase_list (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ z, Phases J V z := by
  by_cases nj : J = 0
  · subst J; exact real_list _
  exact imaginary_list s a nj

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! At the first exceptional power the earlier traces are small and every multiple remains close to a phase. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {D : Finset (Rot E)} {Q H r q : ℕ} {ε θ : ℝ} {w : Labels E → ℂ}

theorem Phases.norm (p : Phases J V w) (k : ℕ) :
    ‖∑ i, (w i)^k‖ = Fintype.card (Labels E) * bias J (V^k) := by
  rw [p.power,norm_mul,Complex.norm_natCast]
  rfl

theorem Phases.moments (p : Phases J V w)
    (low : ∀ j, 0 < j → j < r → bias J (V^j) ≤ 1/100)
    (flat : FlatPowers J (V^r) H ε) : Moments w H r ε := by
  refine ⟨p.unit,?_,?_⟩
  · intro j jp hj
    rw [p.norm]
    exact (mul_le_mul_of_nonneg_left (low j jp hj) (by positivity)).trans_eq (by ring)
  intro j hj
  simp_rw [← pow_mul]
  rw [p.norm,pow_mul]
  have g := mul_le_mul_of_nonneg_left (flat j hj.le)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Labels E)))
  rwa [mul_sub,mul_one] at g

theorem identity_phases [Nontrivial E] (s : ScalarList J K) :
    Phases J 1 (1 : Labels E → ℂ) := by
  refine ⟨by simp,?_⟩
  intro k
  simp [rotTrace,ctau_one (scalar_skew (scalar_cases s).1)]

theorem choose_phases [Nontrivial E] (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ w, Phases J V w ∧ (V = 1 → w = 1) := by
  by_cases e : V = 1
  · subst V; exact ⟨1,identity_phases s,fun _ => rfl⟩
  obtain ⟨v,p⟩ := phase_list s a
  exact ⟨v,p,fun h => (e h).elim⟩

theorem first_order [Nontrivial E] (s : ScalarList J K) (b : Early D J ε θ)
    (a : EarlyOrbit D J H Q V) (hp : 0 < H) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (p : Phases J V w) (start : bias J V ≤ 1/100)
    (high : ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)) :
    ∃ r, 2 ≤ r ∧ r ≤ Q ∧ Moments w H r ε := by
  let u := (Icc 1 Q).filter (fun j => 1/100 < bias J (V^j))
  have ne : u.Nonempty := by
    obtain ⟨j,hj,g⟩ := high
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := u.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ u from min'_mem u ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have n : r ≠ 1 := by
    intro e
    rw [e,pow_one] at h
    exact h.not_ge start
  refine ⟨r,by omega,rq,p.moments ?_ (b.flat s en tiny hp
    (fun j hj => a.lift rq j (by omega)) h)⟩
  intro j jp hj
  exact le_of_not_gt fun g => hj.not_ge (min'_le u j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The detector evaluated on relative products has controlled row degree and exponentially suppresses every short resonance. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {H Q N m t : ℕ} {ε a θ : ℝ} {D : Finset (Rot E)}

structure Screen (B : Type) [Fintype B] (Q H N m t : ℕ) (ε a : ℝ) where
  f : Interpolator Q m H (weight N) (Fin (width t))
  p : Fin (8*N) → Fin (width t) → B
  good : TestsAt Q p
  i : Fin (width t)
  count : 0 < N
  low : 64*width t*ε^2 ≤ 1
  room : weight N * (m * (width t * (((128*Q:ℕ):ℝ)*(32/H)))) ≤ a
  pos : 0 ≤ a
  half : a ≤ 1/2
  long : 0 < H

variable [Nontrivial E] {I : Type} {W : Submodule ℝ (I → ℝ)}

def Resonance (J : E →L[ℝ] E) (Q : ℕ) (V : Rot E) : Prop :=
  ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)

theorem Screen.matrix (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (unit : (1 : I → ℝ) ∈ W) (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(orderDegree N t Q m)) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ 2) ∧
      (∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) → |T i j| ≤ a^N) := by
  have : Nonempty (Labels E) := by
    apply Fintype.card_pos_iff.mp
    rw [labels_card]
    exact Nat.mul_pos finrank_pos (by decide)
  choose z phase diag using fun i j => choose_phases s (safe i j).central
  refine ⟨fun i j => detector w.f w.p w.i (z i j),?_,?_,?_,?_⟩
  · intro i
    exact detector_degree _ _ _ (relative_powers unit rows (f i) (phase i))
  · intro i
    change detector w.f w.p w.i (z i i) = 1
    rw [diag i i (inv_mul_cancel _)]
    exact detector_one _ _ _
  · intro i j
    exact detector_bound _ _ _ w.count _ (phase i j).unit
  intro i j e hit
  obtain ⟨r,lo,hi,mom⟩ := first_order s b (safe i j) w.long en tiny (phase i j)
    (thin i j e) hit
  exact detector_small _ _ _ w.count w.pos w.half w.long w.good lo hi mom w.low w.room

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Multiply the Gram powers by the real detector. A factor two in its bound is absorbed by a slightly tighter ordinary correlation threshold. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

theorem Screen.rank [Fintype I] (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (f : I → Rot E) (safe : ∀ i j, EarlyOrbit D J H Q ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (deg : orderDegree N t Q m ≤ M) (kp : 0 < k) (decay : a^N ≤ u^k)
    (pair : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ u ∨ Resonance J Q ((f i)⁻¹*f j))
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(u^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  obtain ⟨T,mem,diag,bound,hit⟩ := w.matrix s b en tiny f safe thin one rows
  have corr (i j : I) (ne : i ≠ j) : |⟪v i,v j⟫^k*T i j| ≤ u^k := by
    rw [abs_mul,abs_pow]
    rcases pair i j ne with e|e
    · have cap : |T i j| ≤ 2^k := (bound i j).trans
        (le_self_pow₀ (by norm_num) kp.ne')
      refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ |⟪v i,v j⟫|^k)).trans ?_
      rw [mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) e _
    have l : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) l)).trans
      ((hit i j ne e).trans decay)
  have g := polynomial_code (a := u) (stdOrthonormalBasis ℝ F) v unit p M k T
    (fun i => row_power_mono one deg (mem i)) diag corr
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at g
  exact g (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The entropy and tuple counts fit with a polynomial amount of slack. The interpolation power is much smaller than the order cutoff. -/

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

namespace Spectrum

set_option exponentiation.threshold 1500000
variable {t d e h i j k l m n Q N : ℕ}

theorem width_pos (big : 6000001 ≤ t) : 0 < width t :=
  Nat.mul_pos (by decide) (pow_pos (by omega) _)

theorem width_le (big : 6000001 ≤ t) : width t ≤ t^5 := by
  rw [width,pow_succ' t 4]
  exact Nat.mul_le_mul_right _ (by omega)

theorem power_two (big : 6000001 ≤ t) (le : k ≤ 600000) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem bin_price (big : 6000001 ≤ t) (q : Q ≤ t^13061) :
    binCount Q (width t) ≤ 2^(t^8) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^13062 := by
    have v : 0 < t^13061 := by positivity
    rw [pow_succ' t 13061]
    exact (show 256*Q+1 ≤ 257*t^13061 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : (256*Q+1)*(256*Q+1) ≤ 2^(t^2) :=
    (Nat.mul_le_mul a a).trans (by rw [← pow_add]; exact power_two big (by decide))
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (width_le big)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem bins_fit (big : 6000001 ≤ t) (q : Q ≤ t^13061) (dim : d ≤ t^300001)
    (upper : h ≤ 299998) :
    32*(d*t^h)*binCount Q (width t) ≤ 2^(t^12) := by
  have tp : 0 < t := by omega
  have a : 32*(d*t^h) ≤ 2^(t^2) := by
    refine (Nat.mul_le_mul (by omega : 32 ≤ t) (Nat.mul_le_mul_right _ dim)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by omega)
  refine (Nat.mul_le_mul a (bin_price big q)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide))

theorem tests_fit (big : 6000001 ≤ t) (q : Q ≤ t^13061) :
    Fintype.card (Fin Q × Bool) ≤ t^13062 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ t 13061]
  exact Nat.mul_le_mul q (by omega)

theorem test_count (big : 6000001 ≤ t) (q : Q ≤ t^13061)
    (lower : 13063 ≤ h) (d : ℕ) :
    d*2 * (1+Fintype.card (Fin Q × Bool)) ≤ d*t^h := by
  have e := tests_fit big q
  have v : 0 < t^13062 := by exact pow_pos (by omega) _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < t) lower)
  rw [pow_succ' t 13062]
  exact (show _ ≤ 4*t^13062 from (by omega : 2*(1+Fintype.card (Fin Q × Bool)) ≤ 4*t^13062)).trans
    (Nat.mul_le_mul_right _ (by omega))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The order cutoff contributes only once to the row degree. All remaining losses are small powers of the base. -/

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

namespace Spectrum

set_option exponentiation.threshold 1500000
variable {t d e h i j k l m n Q N : ℕ}

theorem degree_price (big : 6000001 ≤ t) (q : Q ≤ t^k) (d h : ℕ) :
    orderDegree (d*t^h) t Q (t^12) ≤ d*t^(h+k+19) := by
  unfold orderDegree
  calc
    _ = d * (2048 * width t * (t^12) * Q * t^h) := by ring
    _ ≤ d * (t * t^5 * t^12 * t^k * t^h) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (width_le big))) q))
    _ ≤ _ := by
      rw [← pow_succ',← pow_add,← pow_add,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem arc_sparse (big : 6000001 ≤ t) (high : 4 ≤ k) :
    64*width t*invPower t k^2 ≤ 1 := by
  have e : 64*(width t:ℝ) ≤ power t 6 := by
    unfold power
    rw [pow_succ' t 5]
    exact_mod_cast Nat.mul_le_mul (by omega : 64 ≤ t) (width_le big)
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul]
  exact e.trans (power_mono big (by omega))

theorem screen_price (big : 6000001 ≤ t) (q : Q ≤ t^13061) (np : 0 < N) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32))) ≤ tower t 3 := by
  have g : (↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32)) ≤ power t 13080 := by
    unfold power
    have h : t^12 * (width t * (128*Q*32)) ≤ t^13080 := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (width_le big)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 128 ≤ t) q) (by omega : 32 ≤ t)))).trans ?_
      rw [← pow_succ' t 13061,← pow_succ,← pow_add,← pow_add]
    exact_mod_cast h
  exact (mul_le_mul (weight_le np) g (by positivity) (by norm_num)).trans
    ((power_gain big (by decide : 13080 < 13081) (by norm_num)).trans
      (polynomial_le_tower big (by decide) 3 (by decide)))

theorem screen_room (big : 6000001 ≤ t) (q : Q ≤ t^13061) (np : 0 < N)
    (long : 3 < l) (span : l < j) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*(32/(tower t j))))) ≤
      (tower t l)⁻¹ := by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (screen_price big q np) (tower_pos _ _).le).trans
    (radix_product big (long.trans span) span)

theorem large_tower (big : 6000001 ≤ t) (h : 3 ≤ j) : 128 ≤ tower t j := by
  have u : (128:ℝ) ≤ t := by exact_mod_cast (by omega : 128 ≤ t)
  refine u.trans ?_
  simpa only [pow_one] using polynomial_le_tower big (by decide : 1 ≤ 10000000) j h

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A cubic power of the scale is enough per dimension for all the simultaneous tests. -/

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

namespace Spectrum

variable {B : Type} [Fintype B] {Q t h d : ℕ}

set_option exponentiation.threshold 1500000

theorem stamp_price (big : 6000001 ≤ t) (q : Q ≤ t^13061) (lower : 3 ≤ h)
    (bd : Fintype.card B = d*2) :
    Fintype.card (Finset B × (B → Stamp Q)) ≤ 2^(d*t^h) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^13062 := by
    have v : 0 < t^13061 := by positivity
    rw [pow_succ' t 13061]
    exact (show 256*Q+1 ≤ 257*t^13061 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : 2*Fintype.card (Stamp Q) ≤ 2^(t^2) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    refine (Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul a a)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by decide)
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,← mul_pow,bd]
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul,mul_comm (t^2),mul_assoc]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp lower

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! All independent choices are made before the relative matrix on which the detector is tested. -/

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

namespace Spectrum

set_option exponentiation.threshold 1500000
variable {t d e h i j k l m n Q N : ℕ}

theorem build_screen {B : Type} [Fintype B] (bd : Fintype.card B = d*2)
    (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^300001)
    (qp : 0 < Q) (q : Q ≤ t^13061) (lower : 3 ≤ h) (upper : h ≤ 299998)
    (high : 4 ≤ k) (long : 3 < l) (span : l < j) :
    Nonempty (Screen B Q (2^(t^j)) (d*t^h) (t^12) t (invPower t k) (tower t l)⁻¹) := by
  have tp : 0 < t := by omega
  have np : 0 < d*t^h := by positivity
  have wide := width_pos big
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [bd]; positivity)
  have ht : 128 ≤ 2^(t^j) := by
    have u := large_tower big (show 3 ≤ j by omega)
    unfold tower at u
    exact_mod_cast u
  obtain ⟨f⟩ := weighted_interpolator (Fin (width t)) ht qp np
    (by rw [Fintype.card_fin]; exact bins_fit big q dim upper)
  obtain ⟨p,g⟩ := bin_tuples big (tests_fit big q) (B := B) (N := d*t^h)
    (stamp_price big q lower bd)
  refine ⟨⟨f,p,g,⟨0,wide⟩,np,arc_sparse big high,?_,(inv_pos.mpr (tower_pos _ _)).le,
    ?_,by positivity⟩⟩
  · rw [show (↑(2^(t^j):ℕ):ℝ) = tower t j by simp [tower]]
    exact screen_room big q np long span
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (large_tower big long.le))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The same packing code accepts any cutoff and depth in the displayed ranges. -/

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

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

set_option exponentiation.threshold 1500000

theorem Screen.card {i j l r : ℕ} (big : 6000001 ≤ t)
    (w : Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K) (b : Early D J ε θ) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (S : Finset I) (f : I → Rot E) (safe : EarlyFamily D J H Q S f) (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^300001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+r ≤ j) (cap : j ≤ l) (hi : l ≤ 300001) (angle : l < j+(i+i))
    (deg : orderDegree N t Q m ≤ finrank ℝ E*t^r)
    (decay : a^N ≤ invPower t (i+1)^(finrank ℝ E*t^j))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J Q ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have tp : 0 < t := by omega
  have dp : 0 < finrank ℝ E := finrank_pos
  have small := filter_small big dp dim size deg room cap angle
  have h := w.rank s b en tiny (fun x : S => f x) (fun x y => safe x x.property y y.property)
    (fun x y e => thin x x.property y y.property (fun l => e (Subtype.ext l)))
    (fun x => v x) (fun x => unit x x.property) le_rfl (by positivity) decay
    (fun x y e => (pair x x.property y y.property (fun l => e (Subtype.ext l))).imp_left
      (fun g => (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
        (invPower_gain big (by omega) (by norm_num)))) small
  rw [Fintype.card_coe] at h
  exact h.trans (filter_price big dp dim size deg room cap hi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The minor size may be chosen independently in the original space and on the projected vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t d e n j i k m l r M L H a z : ℕ}

theorem arcThreshold_few_at (small : ((Rotations.Interval.Pilot.splitAt e)+20) ≤ a) (big : 6000001 ≤ t) (_lo : 287395 ≤ e)
    (dim : d ≤ t^(e+1)) :
    3000*((d:ℝ)*arcThreshold t e ^2) ≤ ((t^a:ℕ):ℝ) := by
  have h : (d:ℝ) ≤ power t (e+1) := by unfold power; exact_mod_cast dim
  change _ ≤ power t a
  rw [arcThreshold,sq,invPower_mul,← mul_assoc,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),power_mul]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (power_gain big (by omega) (by norm_num))

theorem resonance_exponent_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 20160+a) :
    t^3*(d*t^j) ≤ t^20160*(d/1024*t^a) := by
  have b : d ≤ d/1024*t :=
    (show d ≤ d/1024*2048 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_left_comm,← pow_add,mul_left_comm (t^20160),← pow_add]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem resonance_decay_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 20160+a)
    (ip : i ≤ 300001) :
    (tower t 20160)⁻¹^(d/1024*t^a) ≤ invPower t i^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by omega) 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (resonance_exponent_at big size cap)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A gap in scalar traces and the same gap for all the relevant powers allow a degree-two test on pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 1200000

abbrev GapAt (t e i : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (i+2))

theorem gap_room (big : 6000001 ≤ t) (i : ℕ) :
    invPower t (i+2)+8*invPower t (i+2) ≤ invPower t (i+1) := by
  linarith only [invPower_gain big (by omega : i+1 < i+2) (by norm_num : (9:ℝ) ≤ 6000001)]

theorem gap_tiny (big : 6000001 ≤ t) (i : ℕ) : 2*invPower t (i+2) < 1 := by
  linarith only [invPower_tiny big (by omega : 1 ≤ i+2)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Order-two resonance filtering in a lower-dimensional projection, with a polynomial smaller than the singular minor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000
variable {t e d j i f : ℕ}

open BGT.Gap.Power.Rotations.Interval.Pilot.Sketch.Spectrum
variable [Nontrivial E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem SafeFamily.cheap_count (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (smin : 1 ≤ i) (smax : i ≤ 300001)
    (cap : j+5 ≤ 20160+270000) (room : 270022 ≤ j)
    (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (lo : j ≤ l) (hi : l ≤ 300001) (angle : l < j+(i-1+(i-1)))
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (close : ∀ x ∈ S, ∀ y ∈ S,
      |⟪v x,v y⟫| ≤ |tau (op ((R x)⁻¹*R y))| + 8*invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (by decide : 0 < 2)
    (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide : 13061 ≠ 0) _))
    (by decide : 3 ≤ 270000) (by decide)
    (show 4 ≤ (e-((Rotations.Interval.Pilot.splitAt e)+10))/2 by have h := scale.lo; unfold Rotations.Interval.Pilot.splitAt; split <;> omega) (by decide : 3 < 20160)
    (by decide : 20160 < 20161)
  have safe : EarlyFamily D J (arcLength t) 2 S R := by
    intro x hx y hy
    have u := p x hx y hy
    exact ⟨u.central,fun k hk => u.powers k (hk.trans (Nat.mul_le_mul_right _ (openingPowers_two big)))⟩
  have deg := degree_price big (show 2 ≤ t^1 by rw [pow_one]; omega) (finrank ℝ E) 270000
  have decay : (tower t 20160)⁻¹^(finrank ℝ E*t^270000) ≤
      invPower t (i-1+1)^(finrank ℝ E*t^j) := by
    refine le_trans ?_ (resonance_decay_at big (scale.large big) cap (by omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := i-1) (j := j) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) S R safe thin v unit scale.max size
    (by omega : 2+(270000+1+19) ≤ j) lo hi angle deg decay ?_
  intro x hx y hy ne
  have m := EarlyOrbit.mem (safe x hx y hy) (by decide) (arcLength_pos t)
  rcases le_or_gt (bias J (((R x)⁻¹*R y)^2)) (1/100) with a|a
  · have u := b.low m (thin x hx y hy ne) a
    have y₀ := (Complex.abs_re_le_norm (ctau J (op ((R x)⁻¹*R y)))).trans u
    rw [show i-1+2=i+1 by omega]
    exact Or.inl ((close x hx y hy).trans ((add_le_add y₀ le_rfl).trans (gap_room big i)))
  exact Or.inr ⟨2,mem_Icc.mpr ⟨by decide,le_rfl⟩,a⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
