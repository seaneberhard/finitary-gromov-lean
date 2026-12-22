/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalAngleSeparation
public import PowerGap.IntervalDiscReturnStart
public import PowerGap.IntervalFieldColumn
public import PowerGap.IntervalJetRoom
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalJointCluster
public import PowerGap.IntervalNearScalar
public import PowerGap.IntervalPhaseAverage
public import PowerGap.Labels
public import PowerGap.PilotPrelude

/-! A large power of an otherwise separated rotation forces exponential decay in the filter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Absence of the two useful kinds of short word forces a gap in the scalar trace, stable under powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A flat orbit differs from a scalar by a short rectangular product and a tiny operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The cost of two rectangular factors at a prescribed fine scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A neighbourhood of elements with a nearly scalar orbit admits a fine cover in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Separate relative products with large trace from scalar clusters before using a polynomial code. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The loss from passing to a family with small pairwise scalar traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

variable [Nontrivial E]

theorem EarlyFamily.cluster (p : EarlyFamily D J H Q S R) (s : ScalarList J K)
    (b : Early D J ε θ) (ph : 0 < H) (pq : 0 < Q) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 < η) (room : 8/H ≤ η^2)
    (fits : 2+η/4 ≤ 2^l*(η/4)) (le : 10*η ≤ δ)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ n) :
    price S R δ ≤ n * 2^(l*2 + 2*l*(r*finrank ℝ E)) := by
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let score := fun i j => bias J ((R i)⁻¹*R j)
  have sym (i j) : score i j = score j i := by
    rw [show score i j = bias J ((R i)⁻¹*R j) from rfl,← bias_reverse s,
      mul_inv_rev,inv_inv]
  have self (i) (_ : i ∈ S) : 1/50 ≤ score i i := by
    simp only [score,inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  have bound (T : Finset I) (t : T ⊆ S)
      (g : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → score i j < 1/50) : T.card ≤ n :=
    cap T t fun i hi j hj e =>
      b.small ((p i (t hi) j (t hj)).mem pq ph) nn tiny (g i hi j hj e)
  obtain ⟨T,h,j,hj,c,u⟩ := score_cluster S ne (fun i => op (R i)) δ score (1/50)
    sym self bound
  refine c.trans (Nat.mul_le_mul_left _ (flat_cover _ _ s (R j)
    (fun i hi => (p j hj i (h hi)).central) ?_ ph nn tiny few pos room fits le))
  intro i hi
  exact b.flat s nn tiny (by omega) ((p j hj i (h hi)).initial pq)
    ((by norm_num : (1:ℝ)/100 < 1/50).trans_le (u i hi))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Estimates on a subspace of bounded codimension for rotations and their products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {r q : ℕ} {ε δ η : ℝ} {P Q : Submodule ℝ E} {u v : ℂ}

def NearOn (V : Rot E) (A : E →L[ℝ] E) (r : ℕ) (ε : ℝ) :=
  ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧
    ∀ x ∈ Pᗮ, ‖V x-A x‖ ≤ ε*‖x‖

theorem NearOn.mult (a : NearOn U 1 r ε) (b : NearOn V 1 q δ) :
    NearOn (U*V) 1 (r+q) (ε+δ) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  change ‖U (V x) - x‖ ≤ _
  rw [add_mul,add_comm (ε*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ l)
  rw [← map_sub,U.norm_map]
  exact g

theorem scalar_norm_on_unit (s : ScalarList J K) (u : ℂ) (n : ‖x‖ = 1) :
    ‖scaleMatrix J u - 1‖ ≤ ‖scaleMatrix J u x - x‖ := by
  have h : scaleMatrix J u - 1 = scaleMatrix J (u-1) := by
    simp [scaleMatrix,sub_smul]
    abel
  change ‖scaleMatrix J u - 1‖ ≤ ‖(scaleMatrix J u - 1) x‖
  rw [h]
  rcases (scalar_cases s).1 with a|a
  · rw [a,scaleMatrix,smul_zero,add_zero,norm_smul,smul_apply,norm_smul,
      one_apply_eq_self,n,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [map_one] using norm_op (1 : Rot E))
  refine (scale_bound (Or.inr a) _).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq (x := scaleMatrix J (u-1) x),
    ← adjoint_inner_left,← mul_apply_eq_comp,scale_gram a,smul_apply,
    one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq,n,one_pow,mul_one]

theorem NearOn.realign (a : NearOn U 1 q δ) (b : NearOn U (scaleMatrix J u) r η)
    (s : ScalarList J K) (dim : q+r < finrank ℝ E) :
    NearOn U 1 r (δ+2*η) := by
  obtain ⟨Q,w,p⟩ := a
  obtain ⟨P,z,f⟩ := b
  obtain ⟨x,h,n⟩ := perp_unit ((add_rank_bound Q P).trans_lt ((Nat.add_le_add w z).trans_lt dim))
  have k := p x (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) h)
  have t := f x (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) h)
  have u₀ : ‖scaleMatrix J u - 1‖ ≤ η+δ := by
    refine (scalar_norm_on_unit s u n).trans ?_
    rw [n,mul_one] at k t
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans ?_
    rw [norm_sub_rev _ (U x)]
    exact add_le_add t k
  refine ⟨P,z,?_⟩
  intro y hy
  have i := ((scaleMatrix J u-1).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right u₀ (norm_nonneg _))
  rw [sub_apply] at i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u y) _).trans
    ((add_le_add (f y hy) i).trans_eq (by ring))

theorem NearOn.translate (a : NearOn U (scaleMatrix J u) r η)
    (b : NearOn V (scaleMatrix J v) r η) (s : ScalarList J K)
    (close : ‖u-v‖ ≤ η) : NearOn (U⁻¹*V) 1 (r+r) (3*η) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  have i := ((scaleMatrix J u - scaleMatrix J v).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((scale_difference (scalar_cases s).1 _ _).trans close) (norm_nonneg _))
  rw [sub_apply] at i
  change ‖U.symm (V x) - x‖ ≤ _
  rw [← U.norm_map (_ - _),map_sub,U.apply_symm_apply,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u x) _).trans ?_
  have e := norm_sub_le_norm_sub_add_norm_sub (scaleMatrix J u x) (scaleMatrix J v x) (V x)
  rw [norm_sub_rev (scaleMatrix J v x) (V x)] at e
  exact (add_le_add l (e.trans (add_le_add i g))).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Use the smaller of the ambient volume estimate and the word count for a window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [DecidableEq (Rot E)] in
theorem window_volume (big : 6000001 ≤ t) {k m : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (charge : e+55 ≤ k+m)
    (h : Apart b (fixedR t)) : b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  classical
  have w := unit_family_cost (univ : Finset b) (fun Y => op Y.val)
    (fun _ _ => norm_op _) (t^39)
  rw [BGT.Walks.end_dim] at w
  have a : (univ : Finset b).card ≤ 2^((t^39+3)*(finrank ℝ E)^2) := by
    refine le_trans (card_le_cost ?_) w
    intro X _ Y _ ne
    exact (fixed_floor big (t^32) (by omega)).trans_lt
      ((h _ X.property _ Y.property (fun z => ne (Subtype.ext z))).trans_le
        (separation_le _ _))
  rw [card_univ,Fintype.card_coe] at a
  refine a.trans (Nat.pow_le_pow_right (by decide) ?_)
  have tp : 0 < t := by omega
  have p : t^39+3 ≤ t^40 := by
    have g := Nat.le_self_pow (by decide : (39:ℕ) ≠ 0) t
    have j := Nat.mul_le_mul_right (t^39) (show 2 ≤ t by omega)
    rw [pow_succ' t 39]
    omega
  rw [sq,Nat.mul_left_comm, Nat.mul_assoc (finrank ℝ E),← pow_add]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul p size).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

omit [DecidableEq (Rot E)] in
theorem local_window_cap (big : 6000001 ≤ t) {k m v : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (low : t^e ≤ finrank ℝ E)
    (charge : min (2*e+55) (v+1) ≤ e+k+m)
    (h : Apart b (fixedR t)) (cap : b.card ≤ 2^(t^v)) :
    b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  rw [min_le_iff] at charge
  rcases charge with a|a
  · exact window_volume big size (by omega) h
  refine cap.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Transfer good columns to both the difference and its adjoint and bound the missing corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
variable {P Q : Submodule ℝ E} {r s : ℝ}

theorem field_free_full (a : ScalarList J K) (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry (field_free a h)
  have w (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal a (u hy))
  refine perp_symmetry (sup_le (sup_le u ?_) (sup_le ?_ ?_))
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.1
  · rintro _ ⟨y,hy,rfl⟩
    exact (w y hy).2.2.2

theorem GoodColumns.perturb (v : GoodColumns J K Q A r) (b : ‖B-A‖ ≤ s) :
    GoodColumns J K Q B (r+s) := by
  intro x f n
  have i := add_le_add (v x f n) ((offLine_norm J K (B-A) n).trans b)
  unfold offLine at *
  have u := (norm_add_le _ _).trans i
  rw [← map_add,sub_apply,add_sub_cancel] at u
  exact u

theorem GoodColumns.unbase (a : GoodColumns J K Q (offset (U⁻¹*V)) (r * ‖offset (U⁻¹*V)‖))
    (u : ‖offset U‖ ≤ r) (v : ‖offset V‖ ≤ r) :
    GoodColumns J K Q (op V-op U) (2*r*‖op V-op U‖) ∧
    GoodColumns J K Q (adjoint (op V-op U)) (2*r*‖op V-op U‖) := by
  rw [← relative_norm,two_mul,add_mul]
  have e : op V - op U - offset (U⁻¹*V) = offset U * offset (U⁻¹*V) := by
    rw [offset,offset,sub_mul,one_mul,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]
  have q : ‖adjoint (op V-op U) + offset (U⁻¹*V)‖ ≤ r*‖offset (U⁻¹*V)‖ := by
    have f : adjoint (op V-op U) + offset (U⁻¹*V) =
        offset (U⁻¹*V) * (1-op V⁻¹) := by
      rw [map_sub,reverse_adj,reverse_adj,offset,mul_sub,mul_one,sub_mul,one_mul,← map_mul,
        mul_inv_cancel_right]
      abel
    rw [f]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev,shift_inverse,mul_comm]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  refine ⟨a.perturb (by
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))),?_⟩
  have l : GoodColumns J K Q (-adjoint (op V-op U)) (r*‖offset (U⁻¹*V)‖+r*‖offset (U⁻¹*V)‖) := by
    apply a.perturb
    rwa [sub_eq_add_neg,← neg_add,norm_neg]
  intro x f n
  simpa only [offLine,neg_apply,map_neg,norm_neg] using l x f n

theorem GoodColumns.left (a : ScalarList J K) (p : 0 ≤ r)
    (g : GoodColumns J K Q (adjoint A) r) (h : z ∈ forbidden J K Q) (w : ‖z‖ = 1) :
    ‖(forbidden J K Q)ᗮ.starProjection (A z)‖ ≤ r := by
  let P := forbidden J K Q
  refine unit_detect p (Pᗮ.starProjection_apply_mem _) ?_
  intro x hx n
  have u := inner_estimate (offLine J K (adjoint A) x) w.le
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    ← adjoint_inner_right,real_inner_comm]
  have l := u.trans (g x (field_free a hx) n)
  have k := perp_symmetry (field_free_full a hx) h
  rwa [offLine,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr k] at l

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Record the exceptional square and at most four coordinates from each good column. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

abbrev SquareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → P) × ((i : Fin (finrank ℝ Pᗮ)) →
    fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i))

def squareRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    SquareRecord J K P :=
  (fun i => P.orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ P) i)),fun i =>
    (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto
      (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem square_record_sub (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    squareRecord J K P (A-B) = squareRecord J K P A - squareRecord J K P B := by
  apply Prod.ext
  · funext i
    exact map_sub P.orthogonalProjectionOnto _ _
  funext i
  exact map_sub (fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)).orthogonalProjectionOnto _ _

theorem square_record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖squareRecord J K P (op U)‖ ≤ 1 := by
  have h (T W : Submodule ℝ E) (i : Fin (finrank ℝ W)) :
      ‖T.orthogonalProjectionOnto (op U ((stdOrthonormalBasis ℝ W) i))‖ ≤ 1 := by
    apply (T.orthogonalProjectionOnto.le_opNorm (U ((stdOrthonormalBasis ℝ W) i))).trans
    rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ W).orthonormal.norm_eq_one,mul_one]
    exact T.orthogonalProjectionOnto_norm_le
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (h P P))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => h _ Pᗮ i))

theorem square_record_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (SquareRecord J K P) ≤ (finrank ℝ P)^2 + 4*finrank ℝ E := by
  unfold SquareRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  refine (Nat.add_le_add le_rfl (sum_le_sum fun i _ => line_rank_le J K
    ((stdOrthonormalBasis ℝ Pᗮ) i))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
  rw [mul_comm (finrank ℝ Pᗮ)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ Pᗮ.finrank_le)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A count in terms of the square of the exceptional dimension and a linear term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {r s : ℝ} {B : E →L[ℝ] E}

theorem square_op_norm (a : ScalarList J K) (p : 0 ≤ r) (h : GoodColumns J K Q A r)
    (h' : GoodColumns J K Q (adjoint A) r) (d : ‖squareRecord J K (forbidden J K Q) A‖ ≤ s) : ‖A‖ ≤ dR E * (s+r) := by
  let P := forbidden J K Q
  have b : 0 ≤ s := (norm_nonneg _).trans d
  have v := add_nonneg b p
  have t (K : Submodule ℝ E) (x : E)
      (u : ‖K.starProjection x‖ ≤ s) (w : ‖Kᗮ.starProjection x‖ ≤ r) : ‖x‖ ≤ s+r := by
    have l := (norm_add_le _ _).trans (add_le_add u w)
    rwa [starProjection_add_starProjection_orthogonal] at l
  have left (i) : ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ P
    exact t P _ ((pi_norm_le_iff_of_nonneg b).mp ((norm_fst_le _).trans d) i)
      (h'.left a p (e i).prop (e.orthonormal.norm_eq_one i))
  have right (i) : ‖A ((stdOrthonormalBasis ℝ Pᗮ) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ Pᗮ
    exact t (fieldLine J K (e i)) _ ((pi_norm_le_iff_of_nonneg b).mp ((norm_snd_le _).trans d) i)
      (h _ (field_free a (e i).prop) (e.orthonormal.norm_eq_one i))
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) v)
  intro z
  have f (S : Submodule ℝ E)
      (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ S) i)‖ ≤ s+r) :
      ‖A (S.starProjection z)‖ ≤ dR S * (s+r) * ‖z‖ := by
    refine (column_image (S.starProjection_apply_mem z) v c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dR_nonneg _) v))
    exact (S.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) S.starProjection_norm_le)
  have k := (norm_add_le _ _).trans (add_le_add (f P left) (f Pᗮ right))
  rw [← map_add,starProjection_add_starProjection_orthogonal,← add_mul,← add_mul,
    dR,dR,← Nat.cast_add,finrank_add_finrank_orthogonal] at k
  exact k

theorem square_separate (a : ScalarList J K) (p : 0 ≤ r)
    (small : 4*dR E*r ≤ 1) (h : GoodColumns J K Q (A-B) (2*r*‖A-B‖) ∧
      GoodColumns J K Q (adjoint (A-B)) (2*r*‖A-B‖))
    (large : 4*dR E*s < ‖A-B‖) :
    s+s ≤ ‖squareRecord J K (forbidden J K Q) A - squareRecord J K (forbidden J K Q) B‖ := by
  rw [← square_record_sub]
  by_contra! e
  have b := square_op_norm a (by positivity) h.1 h.2 e.le
  linarith only [b,large,mul_le_mul_of_nonneg_right small (norm_nonneg (A-B))]

theorem square_count (a : ScalarList J K) {F : Finset (Rot E)} {l : ℕ}
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (e : 0 < s) (fit : 1+s ≤ 2^l*s)
    (near : ∀ U ∈ F, ‖offset U‖ ≤ r)
    (large : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 4*dR E*s < ‖op U - op V‖)
    (pair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
      GoodColumns J K Q (offset (U⁻¹*V)) (r*‖offset (U⁻¹*V)‖)) :
    F.card ≤ 2^(l*((4*finrank ℝ Q)^2+4*finrank ℝ E)) := by
  let P := forbidden J K Q
  let f := fun U : Rot E => squareRecord J K P (op U)
  have recs (V) (v : V ∈ F) (U) (u : U ∈ F) (ne : V ≠ U) :
      s+s ≤ ‖f V - f U‖ :=
    square_separate a p small ((pair U u V v ne.symm).unbase (near U u) (near V v)) (large V v U u ne)
  refine (ball_count F f e fit (fun U _ => square_record_small _ _ _ U) recs).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  have v : finrank ℝ P ≤ 4*finrank ℝ Q := forbidden_rank J K Q
  exact Nat.mul_le_mul_left _ ((square_record_rank J K P).trans
    (Nat.add_le_add (Nat.pow_le_pow_left v _) le_rfl))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
