/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotMixedDiagonal
public import PowerGap.IntervalPilotRealPhase
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.PilotPrelude

/-! A large real trace away from the scalar case forces many separated real eigenvalues of the symmetric part. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable [Nontrivial E]

theorem mixed_peak {z : ℂ} {v u : ℝ} (h : ‖z‖ ≤ 1) (p : 0 < u) (lo : u ≤ v)
    (e : v^2 = (1+z.re)/2)
    (test : ‖z‖ ≤ 1/100 ∨ 1-‖z‖ ≤ u^2/4) :
    v/3 ≤ ‖(1+z)/2‖ := by
  rcases test with a|a
  · have w : v ≤ 1 := by nlinarith only [e,h,Complex.re_le_norm z]
    rw [norm_div]
    norm_num
    linarith only [w,a,show (1:ℝ) ≤ ‖1+z‖+‖z‖ by simpa using norm_sub_le (1+z) z]
  have b : ‖(1+z)/2‖^2 = v^2 - (1-‖z‖^2)/4 := by
    rw [norm_div,div_pow,e]
    norm_num
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [b,a,h,lo,p,mul_le_mul_of_nonneg_right lo p.le,sq_nonneg (v-u),
    sq_nonneg (1-‖z‖)]

theorem cosine_mixed_lower (p : ScalarList J K) (V : Rot E) (c : ℝ) :
    dR E * (‖(1+rotTrace J (V*V))/2‖ - |c| * bias J V) ≤
       ∑ i, |angleValues V i-c| := by
  have e (i) : (cosOp V-c • (1 : E →L[ℝ] E)) (angleBasis V i) =
      (angleValues V i-c) • angleBasis V i := by
    rw [sub_apply,(angle_diag V).eval,smul_apply,sub_smul]
    rfl
  apply le_trans _ (mixed_diagonal p V e)
  rw [ctau_mul_cos p]
  apply mul_le_mul_of_nonneg_left _ (dR_nonneg E)
  have u := norm_sub_norm_le ((1+rotTrace J (V*V))/2) (c*rotTrace J V)
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs] at u

theorem cosine_second (V : Rot E) :
    |tau (op V)|^2 ≤ (1+tau (op (V*V)))/2 := by
  let z := angleValues V
  have d := dR_pos (E := E)
  have y : ∑ i, z i = dR E * tau (op V) := by
    rw [← cosOp_trace V,tau_eq,mul_inv_cancel_left₀ d.ne',realTr_basis (angleBasis V)]
    refine sum_congr rfl fun i _ => ?_
    rw [(angle_diag V).eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
      (angleBasis V).orthonormal.norm_eq_one,one_pow,mul_one]
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,y] at e
  unfold z at e
  rw [cosine_square_mean,mul_pow] at e
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos d)
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every proposed center misses a fixed fraction of the real eigenvalues, except in the near-scalar case. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable [Nontrivial E] {u : ℝ}

theorem angles_apart (p : ScalarList J K) (pos : 0 < u)
    (tr : u ≤ |tau (op V)|) (low : bias J V ≤ 1/100)
    (square : bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ u^2/4) (c : ℝ) :
    finrank ℝ E < 512*(univ.filter fun i => u/100 ≤ |angleValues V i-c|).card := by
  let v := √((1+tau (op (V*V)))/2)
  have e := cosine_second V
  have f : v^2 = (1+tau (op (V*V)))/2 := Real.sq_sqrt ((sq_nonneg _).trans e)
  have y : u ≤ v := tr.trans (le_of_sq_le_sq (e.trans_eq f.symm) (Real.sqrt_nonneg _))
  have h := mixed_peak (rotTrace_bound p (V*V)) pos y f square
  have : NeZero (finrank ℝ E) := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  refine (Fintype.card_fin _).symm.trans_lt (many_distances (angleValues V) (pos.trans_le y) ?_ (u/100) c
    (by positivity) (by linarith) ?_)
  swap
  · rw [Fintype.card_fin]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (dR_nonneg E)) (cosine_mixed_lower p V c)
    exact sub_le_sub h (mul_le_mul_of_nonneg_left low (abs_nonneg _) |>.trans_eq (by ring))
  · rw [Fintype.card_fin,cosine_square_mean,f]
    exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large power of an otherwise separated rotation forces exponential decay in the filter. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable [Nontrivial E] {x a : ℝ} {q m r : ℕ}

theorem resonance_kill (s : ScalarList J K) (c : Commute J (op V))
    (p : 0 < q) (hp : 0 < H) (pos : 0 < x) (tr : x ≤ |tau (op V)|)
    (low : bias J V ≤ 1/100)
    (square : bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ x^2/4)
    (f : FlatPowers J (V^q) (2*H) ε) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r)
    (space : 1024*r ≤ finrank ℝ E) (size : 1024*m ≤ finrank ℝ E)
    (lo : 0 ≤ a) (hi : a ≤ 1) (room : 8/H ≤ a*(x/100)) :
    |angleFilter (2*r) q V| ≤ a^(m*r) := by
  have d : Commute J (op (V^q)) := by rw [map_pow]; exact c.pow_right q
  obtain ⟨u,X,h⟩ := flat_mean s d f hp nn tiny
  let bad := badVectors (angleBasis V) X
  have cnt : bad.card ≤ r := by exact_mod_cast (flat_bad h (angleBasis V)).trans few
  refine filter_kill (by rw [Fintype.card_fin]; omega) (angleValues_unit V) p
    (by positivity : 0 < x/100) lo hi bad (by omega) ?_ ?_
  · intro i good j better
    have e := cosine_cluster q h i good
    have g := cosine_cluster q h j better
    rw [abs_le] at e g
    apply le_trans _ room
    rw [show (8:ℝ)/H = 4/H+4/H by ring,abs_le]
    constructor <;> linarith only [e,g]
  intro i
  have b := angles_apart s pos tr low square (angleValues V i)
  simp_rw [abs_sub_comm (angleValues V i)]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Absence of the two useful kinds of short word forces a gap in the scalar trace, stable under powers. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {D D' : Finset (Rot E)} {θ x a : ℝ} {q r m L Q : ℕ}

structure Early (D : Finset (Rot E)) (J : E →L[ℝ] E) (ε θ : ℝ) : Prop where
  upper : ∀ V ∈ D, 1/100 < bias J V → 1-bias J V ≤ ε^2
  lower : ∀ V ∈ D, TwoTraces J V → bias J V ≤ θ

theorem Early.subset (b : Early D J ε θ) (l : D' ⊆ D) : Early D' J ε θ :=
  ⟨fun V hv => b.upper V (l hv),fun V hv => b.lower V (l hv)⟩

theorem Early.low (b : Early D J ε θ) (v : V ∈ D)
    (l : bias J V ≤ 1/100) (h : bias J (V^2) ≤ 1/100) : bias J V ≤ θ := by
  refine b.lower _ v ⟨l.trans (by norm_num),?_⟩
  rw [bias,map_pow] at h
  exact h.trans (by norm_num)

theorem Early.square (b : Early D J ε θ) (v : V^2 ∈ D) (ex : ε^2 ≤ x^2/4) :
    bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ x^2/4 := by
  rw [sq] at v
  exact or_iff_not_imp_left.mpr (fun h => (b.upper _ v (lt_of_not_ge h)).trans ex)

variable [Nontrivial E]

theorem bias_step (s : ScalarList J K) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (a : 1-bias J U ≤ ε^2) (b : 1-bias J V ≤ ε^2) : 1/100 < bias J (U*V) := by
  have h := near_multiplicative s nn a V
  rw [norm_sub_rev] at h
  have g := (norm_sub_norm_le _ _).trans h
  rw [norm_mul] at g
  change bias J U*bias J V-bias J (U*V) ≤ _ at g
  have d : 9/10 ≤ bias J U := by nlinarith only [nn,tiny,a]
  have e : 9/10 ≤ bias J V := by nlinarith only [nn,tiny,b]
  linarith only [mul_le_mul d e (by norm_num) (by unfold bias; positivity),tiny,g]

theorem Early.flat (b : Early D J ε θ) (s : ScalarList J K)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (p : 0 < H)
    (mem : ∀ i ≤ H, V^i ∈ D) (hi : 1/100 < bias J V) : FlatPowers J V H ε := by
  have d := b.upper V (by simpa using mem 1 p) hi
  intro i le
  induction i with
  | zero =>
    simp [bias,ctau_one (scalar_skew (scalar_cases s).1),sq_nonneg]
  | succ i ih =>
    refine b.upper _ (mem _ le) ?_
    rw [pow_succ]
    exact bias_step s nn tiny (ih (by omega)) d

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A flat orbit differs from a scalar by a short rectangular product and a tiny operator. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

open Submodule
variable [Nontrivial E] {r : ℕ} {η : ℝ}

theorem flat_singular (s : ScalarList J K) (p : FlatMean V J H ε u X)
    (few : 3000*(dR E*ε^2) ≤ r) (nn : 0 ≤ η) (room : 8/H ≤ η^2) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧
      ‖(op V-scaleMatrix J u)*Pᗮ.starProjection‖ ≤ η := by
  let Y := op V-scaleMatrix J u
  obtain ⟨b,a,g,l⟩ := gram_diagonal (Y := Y)
  let t := badVectors b X
  refine ⟨axis b t,?_,tail_op nn ?_⟩
  · rw [axis_rank]
    exact_mod_cast (flat_bad p b).trans few
  apply diagonal_bound b b _ (fun i => if i ∈ t then 0 else a i) _ (sq_nonneg _)
  · intro i
    split
    · exact ⟨le_rfl,sq_nonneg _⟩
    next z =>
      refine ⟨l i,(gram_cluster g i z).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (p.gram s) (by norm_num : (0:ℝ)≤2)).trans
        ((by ring : (2:ℝ)*(4/H)=8/H).le.trans room)
  intro i
  change (adjoint Y*Y) ((axis b t)ᗮ.starProjection (b i)) = _
  rw [starProjection_orthogonal_val,axis_proj,map_sub,map_smul,g.eval]
  split <;> simp

theorem flat_factors (s : ScalarList J K) (c : Commute J (op V))
    (f : FlatPowers J V (2*H) ε) (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (non : 0 ≤ η) (room : 8/H ≤ η^2) :
    ∃ (u : ℂ) (A : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (B : E →L[ℝ] EuclideanSpace ℝ (Fin r)),
      ‖u‖ = 1 ∧ ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖op V-scaleMatrix J u-A.comp B‖ ≤ η := by
  obtain ⟨u,X,g⟩ := flat_mean s c f pos nn tiny
  obtain ⟨P,h,l⟩ := flat_singular s g few non room
  obtain ⟨A,B,j,k,e⟩ := project_factors (F := EuclideanSpace ℝ (Fin r))
    (h.trans_eq finrank_euclideanSpace_fin.symm)
  let Y := op V-scaleMatrix J u
  have a : ‖Y‖ ≤ 2 := (norm_sub_le _ _).trans ((add_le_add (norm_op V)
      ((scale_bound (scalar_cases s).1 _).trans_eq g.unit)).trans_eq (by norm_num))
  refine ⟨u,Y.comp A,B,g.unit,(opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) j).trans a),k,?_⟩
  rw [comp_assoc,e]
  rw [starProjection_orthogonal,mul_sub] at l
  exact l

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The cost of two rectangular factors at a prescribed fine scale. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

theorem fine_rectangles (S : Finset I) (A : I → F →L[ℝ] E)
    (small : ∀ i ∈ S, ‖A i‖ ≤ 2) (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4)) :
    cost S A η ≤ 2^(l*(finrank ℝ F * finrank ℝ E)) := by
  have a := volume_cost S A (by positivity : 0 < η/4) (by linarith : (η/4+η/4)+(η/4+η/4) ≤ η)
    fits small
  rwa [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] E) ≃ₗ[ℝ] F →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap] at a

theorem fine_products (S : Finset I) (Y : I → E →L[ℝ] E)
    (A : I → F →L[ℝ] E) (B : I → E →L[ℝ] F)
    (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4))
    (h : ∀ i ∈ S, ‖A i‖ ≤ 2 ∧ ‖B i‖ ≤ 1 ∧ ‖Y i-(A i).comp (B i)‖ ≤ η) :
    cost S Y (5*η) ≤ 2^(2*l*(finrank ℝ F*finrank ℝ E)) := by
  have a := fine_rectangles S A (fun i hi => (h i hi).1) pos fits
  have b := fine_rectangles S B (fun i hi => (h i hi).2.1.trans (by norm_num)) pos fits
  refine (joint_cost S Y A B (σ := η) ?_).trans ((Nat.mul_le_mul a b).trans_eq ?_)
  swap
  · rw [Nat.mul_comm (finrank ℝ E),← pow_add]; congr 1; ring
  intro i hi j hj u v
  have k := rectangle_distance (h i hi).1 (h j hj).2.1 v u
  exact (dist_through _ _ _ _).trans ((add_le_add (add_le_add
    (h i hi).2.2 k) (h j hj).2.2).trans_eq (by ring))

theorem fine_scalars (S : Finset I) (z : I → ℂ) (small : ∀ i ∈ S, ‖z i‖ = 1)
    (pos : 0 < η) (fits : 2+η/4 ≤ 2^l*(η/4)) :
    cost S z (5*η) ≤ 2^(l*2) := by
  have a := volume_cost S z (by positivity : 0 < η/4)
    (by linarith : (η/4+η/4)+(η/4+η/4) ≤ 5*η) fits
    (fun i hi => (small i hi).le.trans (by norm_num))
  rwa [Complex.finrank_real_complex] at a

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A neighbourhood of elements with a nearly scalar orbit admits a fine cover in operator norm. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable [Nontrivial E]

theorem flat_cover (S : Finset I) (R : I → Rot E) (s : ScalarList J K)
    (V : Rot E)
    (c : ∀ i ∈ S, Commute J (op (V⁻¹*R i)))
    (f : ∀ i ∈ S, FlatPowers J (V⁻¹*R i) (2*H) ε)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 < η) (room : 8/H ≤ η^2)
    (fits : 2+η/4 ≤ 2^l*(η/4)) (le : 10*η ≤ δ) :
    price S R δ ≤ 2^(l*2 + 2*l*(r*finrank ℝ E)) := by
  let F := EuclideanSpace ℝ (Fin r)
  let U := fun i => V⁻¹*R i
  have ex (i : I) : ∃ (u : ℂ) (A : F →L[ℝ] E) (B : E →L[ℝ] F),
      i ∈ S → ‖u‖ = 1 ∧ ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖op (U i)-scaleMatrix J u-A.comp B‖ ≤ η := by
    by_cases h : i ∈ S
    · obtain ⟨u,A,B,k⟩ := flat_factors s (c i h) (f i h) ph nn tiny few pos.le room
      exact ⟨u,A,B,fun _ => k⟩
    exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose u A B y using ex
  let Z := fun i => op (U i)-scaleMatrix J (u i)
  have j := fine_scalars S u (fun i hi => (y i hi).1) pos fits
  have g := fine_products S Z A B pos fits (fun i hi => (y i hi).2)
  have dim : finrank ℝ F = r := finrank_euclideanSpace_fin
  rw [dim] at g
  rw [pow_add]
  refine (joint_cost S (fun i => op (R i)) u Z (σ := 5*η) ?_).trans (Nat.mul_le_mul j g)
  intro i _ k _ za zb
  have b := (scale_difference (scalar_cases s).1 _ _).trans za
  have t : ‖op (U i)-op (U k)‖ ≤ δ := by
    rw [show op (U i)-op (U k) =
      (scaleMatrix J (u i)-scaleMatrix J (u k)) + (Z i-Z k) by unfold Z; abel]
    exact (norm_add_le _ _).trans ((add_le_add b zb).trans (by linarith))
  unfold U at t
  rwa [map_mul op,map_mul op,← mul_sub,op_left] at t

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A rank estimate for the product of an ordinary spherical code kernel and an auxiliary Gram kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

variable [Fintype α] [Fintype β]

def wedgePowers (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x : E) (y : F) (a : Sym α k × (Fin m → β)) : ℝ :=
  powers b x a.1 * ∏ j, ⟪y,c (a.2 j)⟫

theorem wedgePowers_dot (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x z : E) (y w : F) (k m : ℕ) :
    ∑ a : Sym α k × (Fin m → β), wedgePowers b c x y a*wedgePowers b c z w a =
      ⟪x,z⟫^k * ⟪y,w⟫^m := by
  have aux : ∑ j : Fin m → β, (∏ i, ⟪y,c (j i)⟫)*(∏ i, ⟪w,c (j i)⟫) = ⟪y,w⟫^m := by
    have h := Fintype.prod_sum (ι := Fin m) (κ := fun _ => β)
      (fun _ i => ⟪y,c i⟫*⟪w,c i⟫)
    simp only [prod_mul_distrib] at h
    rw [← h,prod_const,card_univ,Fintype.card_fin]
    congr 1
    rw [← c.sum_inner_mul_inner y w]
    exact sum_congr rfl fun i _ => congrArg (fun z => ⟪y,c i⟫*z) (real_inner_comm _ _)
  rw [Fintype.sum_prod_type,← powers_dot b,← aux,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem joint_gram_rank (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (f : I → E) (g : I → F) (k m : ℕ)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ ((Fintype.card α+k-1).choose k * (Fintype.card β:ℝ)^m) *
      ∑ i ∈ s, ∑ j ∈ s, (⟪f i,f j⟫^2)^k * (⟪g i,g j⟫^2)^m := by
  have r := gram_rank (fun i => (wedgePowers b c (f i) (g i) : Sym α k × (Fin m → β) → ℝ)) s (by
    intro i hi
    rw [wedgePowers_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p i hi,q i hi]
    simp)
  simp only [wedgePowers_dot,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,mul_comm k 2,mul_comm m 2] at r ⊢
  exact r

theorem gram_count (s : Finset I) (f : I → I → ℝ) (D : ℕ) (c : ℝ)
    (p : ∀ i ∈ s, f i i = 1) (q : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ c)
    (bound : (s.card:ℝ)^2 ≤ D*∑ i ∈ s, ∑ j ∈ s, f i j)
    (small : 2*D*c ≤ 1) (pos : 0 ≤ c) :
    s.card ≤ 2*D := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  have r : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ (s.card:ℝ)^2*c+s.card := by
    refine le_trans (b := ∑ _ ∈ s, ((s.card:ℝ)*c+1)) (sum_le_sum ?_) ?_
    · intro i hi
      have e : ∑ j ∈ s, (c + if i = j then (1:ℝ) else 0) = (s.card:ℝ)*c+1 := by
        simp [sum_add_distrib,hi]
      rw [← e]
      apply sum_le_sum
      intro j hj
      by_cases h : i = j
      · subst j
        simpa [p i hi] using pos
      simp [h,q i hi j hj h]
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have z := bound.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
  have e := mul_le_mul_of_nonneg_left small (sq_nonneg (s.card:ℝ))
  have a : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have w : (s.card:ℝ) ≤ 2*D := by
    apply le_of_mul_le_mul_left _ a
    linarith only [z,e]
  exact_mod_cast w

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The graph factor has dimension at most four to the power d. A small adjustment of the angular parameter pays for 256 graph copies per block of d ordinary factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 21186000
variable {t d n r i j z : ℕ}

theorem blade_copies (size : r ≤ 2^(2*d)) :
    r^(256*t^j) ≤ 2^(512*(d*t^j)) := by
  refine (Nat.pow_le_pow_left size _).trans_eq ?_
  rw [← pow_mul]
  congr 1
  ring

theorem blade_angle (big : 6000001 ≤ t) (size : r ≤ 2^(2*d)) :
    (r:ℝ)^(256*t^j)*invPower t (i+16)^(2*(d*t^j)) ≤ invPower t i^(2*(d*t^j)) := by
  have a : (r:ℝ)^(256*t^j) ≤ power t 16^(2*(d*t^j)) := by
    have b : 2^(512*(d*t^j)) ≤ (t^16)^(2*(d*t^j)) := by
      rw [← pow_mul,← mul_assoc 16,show (16:ℕ)*2=32 by decide,
        show (512:ℕ)*(d*t^j) = 16*(32*(d*t^j)) by ring,pow_mul]
      exact Nat.pow_le_pow_left (by omega : 2^16 ≤ t) _
    unfold power
    exact_mod_cast (blade_copies size).trans b
  refine (mul_le_mul_of_nonneg_right a
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 16 = (power t 16)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem wedge_small (big : 6000001 ≤ t) (dp : 0 < d) (size : n ≤ d*t^300001)
    (rank : r ≤ 2^(2*d)) (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 300002) :
    2*(((n+d*t^j-1).choose (d*t^j)*r^(256*t^j):ℕ):ℝ) *
      invPower t (i+16)^(2*(d*t^j)) ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((n+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(n+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add,room,pow_succ' t 300001,mul_left_comm]
      refine le_trans (b := 16*(d*t^300001)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp (show j ≤ 300001 by omega))
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (Nat.ne_of_gt hj) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,mul_assoc (2*_:ℝ)]
  have b := invPower_pos big (i+16)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (blade_angle big rank) (by positivity) (by positivity)

theorem wedge_cost (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^300001)
    (size : n ≤ d*t^300001) (rank : r ≤ 2^(2*d)) (hj : j ≤ 300001) :
    2*((n+d*t^j-1).choose (d*t^j)*r^(256*t^j)) ≤ 2^(d*t^(j+4)) := by
  rw [← Nat.mul_assoc]
  have c := angular_rectangle_cost big (by decide : 0 ≤ 600002) hj dim dp size
  have w : 2 ≤ 4*t^0 := by simp
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans c) (blade_copies rank)).trans ?_
  rw [← pow_add,mul_left_comm 512,← mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rw [show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  have a := Nat.pow_le_pow_right (by omega : 0 < t) (show j ≤ j+3 by omega)
  have b := Nat.mul_le_mul_right (t^(j+3)) (by omega : 513 ≤ t)
  omega

theorem blade_gain (big : 6000001 ≤ t) (j d : ℕ) (enough : 2*(i+16) ≤ 256*z) :
    (invPower t z^d)^(256*t^j) ≤ invPower t (i+16)^(2*(d*t^j)) := by
  have p (a b : ℕ) : invPower t a ^ b = invPower t (a*b) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [← pow_mul,p,p]
  apply invPower_mono big
  have q := Nat.mul_le_mul_right (d*t^j) enough
  refine le_trans ?_ (q.trans ?_) <;> exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Select a large subfamily where neither of the two Gram entries is too small, measured from one common center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 21186000
variable {t d n r i j z : ℕ}

theorem score_net (s : Finset I) (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i) :
    ∃ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) ∧
      ∀ i ∈ s, ∃ j ∈ b, c ≤ H j i := by
  classical
  let sep := fun t : Finset I => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → H i j < c
  have ok : (s.powerset.filter sep).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [sep]⟩⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image _ Finset.card ok
  obtain ⟨ts,good⟩ := mem_filter.mp ht
  have subset := mem_powerset.mp ts
  refine ⟨t,subset,good,?_⟩
  intro i hi
  by_contra! far
  have miss : i ∉ t := fun mem => (self i hi).not_gt (far _ mem)
  have ht' : insert i t ∈ s.powerset.filter sep := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi subset),?_⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hjt <;> rcases mem_insert.mp hk with rfl|hkt
    · exact (ne rfl).elim
    · rw [sym]; exact far _ hkt
    · exact far _ hjt
    exact good _ hjt _ hkt ne
  have z := maximal _ ht'
  rw [card_insert_of_notMem miss] at z
  omega

variable [Finite I] {Z : Type} [NormedAddCommGroup Z]

theorem score_cluster (s : Finset I) (ne : s.Nonempty) (A : I → Z) (ρ : ℝ)
    (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i)
    (cost_bound : ∀ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) → b.card ≤ n) :
    ∃ r ⊆ s, ∃ j ∈ s, cost s A ρ ≤ n*cost r A ρ ∧ ∀ i ∈ r, c ≤ H j i := by
  classical
  obtain ⟨b,hb,e,v⟩ := score_net s H c sym self
  have ex (i : I) : ∃ j, i ∈ s → j ∈ b ∧ c ≤ H j i := by
    by_cases u : i ∈ s
    · obtain ⟨j,hj,w⟩ := v i u
      exact ⟨j,fun _ => ⟨hj,w⟩⟩
    exact ⟨i,fun z => (u z).elim⟩
  choose g hg using ex
  obtain ⟨l,injl⟩ := number_labels I
  obtain ⟨r,sub,⟨i,hi⟩,p,m⟩ := select_color (fun k => l (g k)) s A ρ ne
  have k : (s.image (fun k => l (g k))).card ≤ n := by
    refine (card_le_card (t := b.image l) ?_).trans
      (card_image_le.trans (cost_bound b hb e))
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hg z hz).1
  refine ⟨r,sub,g i,hb (hg i (sub hi)).1,p.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro j hj
  rw [injl (m i hi j hj)]
  exact (hg j (sub hj)).2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem joint_cluster (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^300001)
    (size : finrank ℝ E ≤ d*t^300001) (rank : finrank ℝ F ≤ 2^(2*d))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 300002)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1)
    (ne : s.Nonempty) (A : I → Z) (ρ : ℝ) :
    ∃ r ⊆ s, ∃ l ∈ s, cost s A ρ ≤ 2^(d*t^(j+4))*cost r A ρ ∧
      ∀ u ∈ r, invPower t (i+16)^(2*(d*t^j)) ≤
        (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j) := by
  let H := fun (l u : I) => (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j)
  let c := invPower t (i+16)^(2*(d*t^j))
  have h (l : I) (hl : l ∈ s) : H l l = 1 := by
    simp [H,p l hl,q l hl]
  refine score_cluster s ne A ρ H c (fun l u => by
    unfold H; rw [real_inner_comm (f l),real_inner_comm (g l)]) ?_ ?_
  · intro l hl
    rw [h l hl]
    exact pow_le_one₀ (invPower_pos big _).le ((invPower_tiny big (by omega)).trans (by norm_num))
  intro b sub e
  refine le_trans ?_ (wedge_cost big dp dim size rank (by omega : j ≤ 300001))
  apply gram_count b H _ c (fun l hl => h l (sub hl))
    (fun l hl u hu neq => (e l hl u hu neq).le) _ (wedge_small big dp size rank hi hj room)
    (pow_nonneg (invPower_pos big _).le _)
  have g₀ := joint_gram_rank (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ F)
    f g (d*t^j) (256*t^j) (s := b) (fun l hl => p l (sub hl)) (fun l hl => q l (sub hl))
  simpa only [H,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] using g₀

theorem score_first {x y : ℝ} (kp : 0 < k)
    (q : |y| ≤ 1) (h : θ^(2*k) ≤ (x^2)^k*(y^2)^m) : θ ≤ |x| := by
  have v := h.trans (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _)
    (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q)))
  rw [← sq_abs x,← pow_mul] at v
  exact le_of_not_gt fun e => v.not_gt (pow_lt_pow_left₀ e (abs_nonneg _) (by positivity))

theorem score_second {x y : ℝ} (big : 6000001 ≤ t) (dp : 0 < d)
    (enough : 2*(i+16) ≤ 256*z) (q : |x| ≤ 1)
    (h : invPower t (i+16)^(2*(d*t^j)) ≤ (x^2)^(d*t^j)*(y^2)^(256*t^j)) :
    invPower t (z+1)^d < y^2 := by
  have e := (blade_gain big j d enough).trans (h.trans
    (mul_le_of_le_one_left (pow_nonneg (sq_nonneg _) _)
      (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q))))
  have c : invPower t (z+1) < invPower t z := by
    linarith only [invPower_gain big (by omega : z < z+1) (by norm_num : (2:ℝ) ≤ 6000001),
      invPower_pos big (z+1)]
  refine lt_of_lt_of_le (pow_lt_pow_left₀ c (invPower_pos big _).le dp.ne') ?_
  have tp : 0 < t := by omega
  exact le_of_not_gt fun f => e.not_gt (pow_lt_pow_left₀ f (sq_nonneg _) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Separate relative products with large trace from scalar clusters before using a polynomial code. -/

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
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

def ThinFamily (S : Finset I) (R : I → Rot E) (J : E →L[ℝ] E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → bias J ((R i)⁻¹*R j) ≤ 1/100

structure EarlyOrbit (D : Finset (Rot E)) (J : E →L[ℝ] E) (H Q : ℕ) (V : Rot E) : Prop where
  central : Commute J (op V)
  powers : ∀ j ≤ Q*(2*H), V^j ∈ D

def EarlyFamily (D : Finset (Rot E)) (J : E →L[ℝ] E) (H Q : ℕ)
    (S : Finset I) (R : I → Rot E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, EarlyOrbit D J H Q ((R i)⁻¹*R j)

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.initial (p : EarlyOrbit D J H Q V) (pos : 0 < Q)
    (j : ℕ) (le : j ≤ 2*H) : V^j ∈ D :=
  p.powers _ (le.trans (Nat.le_mul_of_pos_left _ pos))

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.mem (p : EarlyOrbit D J H Q V) (pos : 0 < Q)
    (ph : 0 < H) : V ∈ D := by simpa using p.initial pos 1 (by omega : 1 ≤ 2*H)

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.lift (p : EarlyOrbit D J H Q V) (b : q ≤ Q)
    (j : ℕ) (le : j ≤ 2*H) : (V^q)^j ∈ D := by
  rw [← pow_mul]
  exact p.powers _ (Nat.mul_le_mul b le)

theorem bias_reverse (s : ScalarList J K) (V : Rot E) : bias J V⁻¹ = bias J V := by
  change ‖rotTrace J V⁻¹‖ = ‖rotTrace J V‖
  rw [rotTrace_inv s,Complex.norm_conj]

variable [Nontrivial E]

omit [Nontrivial E] in
theorem Early.small (b : Early D J ε θ) (v : V ∈ D)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (lo : bias J V < 1/50) : bias J V ≤ 1/100 := by
  by_contra! h
  nlinarith only [b.upper _ v h,nn,tiny,lo]

theorem EarlyOrbit.kill (p : EarlyOrbit D J H Q V) (s : ScalarList J K)
    (b : Early D J ε θ) (hi : 1/100 < bias J (V^q)) (lo : bias J V ≤ 1/100)
    (ph : 0 < H) (pq : 0 < q) (lim : q ≤ Q)
    (pos : 0 < x) (tr : x ≤ |tau (op V)|)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (ex : ε^2 ≤ x^2/4)
    (few : 3000*(dR E*ε^2) ≤ r) (space : 1024*r ≤ finrank ℝ E)
    (size : 1024*m ≤ finrank ℝ E)
    (ap : 0 ≤ a) (ah : a ≤ 1) (room : 8/H ≤ a*(x/100)) :
    |angleFilter (2*r) q V| ≤ a^(m*r) :=
  resonance_kill s p.central pq ph pos tr lo
    (b.square (p.initial (pq.trans_le lim) 2 (by omega)) ex)
    (b.flat s nn tiny (by omega) (p.lift lim) hi) nn tiny few space size ap ah room

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Concentrating the squared traces in one small disk forces relative traces to be almost real. A large remaining trace then fixes the phase of its square. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1600000
variable {t n d : ℕ}

theorem pair_aligned (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε) :
    ‖rotTrace J (U⁻¹*V) - conj (rotTrace J (U⁻¹*V))‖ ≤ 13*ε := by
  let W := U⁻¹*V⁻¹
  have a := u W
  have b := v W
  have r : rotTrace J (U*U*W) = conj (rotTrace J (U⁻¹*V)) := by
    rw [← rotTrace_inv p,mul_inv_rev,inv_inv,← rotTrace_cycle p c]
    congr 1
    unfold W
    group
  have s : rotTrace J (V*V*W) = rotTrace J (U⁻¹*V) := by
    rw [mul_assoc,rotTrace_cycle p d,← rotTrace_cycle p d U⁻¹]
    congr 1
    unfold W
    group
  rw [r] at a
  rw [s] at b
  have z : ‖rotTrace J (V*V)*rotTrace J W-rotTrace J (U*U)*rotTrace J W‖ ≤ ε := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rotTrace_bound p W)).trans e
  rw [norm_sub_rev] at a
  have m := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add z a)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b m).trans_eq (by ring))

theorem pair_real (p : ScalarList J K) (v : PhaseClose J V ε)
    (e : ‖rotTrace J V - conj (rotTrace J V)‖ ≤ 13*ε) :
    (1-tau (op (V*V)))*|tau (op V)| ≤ 19*ε := by
  have w := v V⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,rotTrace_inv p] at w
  have r : ‖rotTrace J (V*V)*conj (rotTrace J V)-rotTrace J (V*V)*rotTrace J V‖ ≤
      13*ε := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rotTrace_bound p _)).trans e
  have l := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w r)
  rw [← one_sub_mul,norm_mul] at l
  have t : 1-tau (op (V*V)) ≤ ‖1-rotTrace J (V*V)‖ := by
    simpa only [rotTrace,Complex.sub_re,Complex.one_re,ctau_re] using
      Complex.re_le_norm (1-rotTrace J (V*V))
  exact (mul_le_mul t (Complex.abs_re_le_norm (rotTrace J V)) (abs_nonneg _) (norm_nonneg _)).trans
    (l.trans_eq (by ring))

theorem phase_excluded [Nontrivial E] (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε) (w : PhaseClose J (U⁻¹*V) ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε)
    (lo : 0 < |tau (op (U⁻¹*V))|) (hi : tau (op (U⁻¹*V)) ≤ 1/5)
    (s0 : 0 < s) (s1 : s ≤ 1) (cost : 19*ε ≤ s^4*|tau (op (U⁻¹*V))|) :
    ⟪blade U,blade V⟫^2 ≤ s^finrank ℝ E := by
  have l := pair_real p w (pair_aligned p c d u v e)
  rw [blade_inner]
  exact graph_decay s0 s1 hi (le_of_mul_le_mul_right (l.trans cost) lo)

theorem phase_slack (big : 6000001 ≤ t) {a i z : ℕ} (h : (z+1)*4+(i+4) < a) :
    19*invPower t a ≤ invPower t (z+1)^4*invPower t (i+4) := by
  have e : invPower t (z+1)^4 = invPower t ((z+1)*4) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [e,invPower_mul]
  exact invPower_gain big h (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
