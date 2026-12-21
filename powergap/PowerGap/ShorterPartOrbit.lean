/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterDiscReturnStart
public import PowerGap.ShorterFieldColumn
public import PowerGap.ShorterJointCluster
public import PowerGap.ShorterNearScalar
public import PowerGap.ShorterRealPhase
public import PowerGap.ShorterResonanceKill

/-! Absence of the two useful kinds of short word forces a gap in the scalar trace, stable under powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A flat orbit differs from a scalar by a short rectangular product and a tiny operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The cost of two rectangular factors at a prescribed fine scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A neighbourhood of elements with a nearly scalar orbit admits a fine cover in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Separate relative products with large trace from scalar clusters before using a polynomial code. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The loss from passing to a family with small pairwise scalar traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Estimates on a subspace of bounded codimension for rotations and their products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Cyclically exchange compressions and ambient operators, keeping the change of trace normalization explicit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

def plane (L : F →ₗᵢ[ℝ] E) :=
  L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap)

def restrictOp (L : F →ₗᵢ[ℝ] E) (V : Rot E) :=
  (adjoint L.toContinuousLinearMap).comp ((op V).comp L.toContinuousLinearMap)

def partTrace (L : F →ₗᵢ[ℝ] E) (V : Rot E) := tau (restrictOp L V)

theorem realTr_rect (A : F →L[ℝ] E) (B : E →L[ℝ] F) :
    realTr (A.comp B) = realTr (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem plane_small : ‖plane L‖ ≤ 1 := by
  rw [plane]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    L.norm_toContinuousLinearMap_le

theorem plane_adj : adjoint (plane L) = plane L := by
  rw [plane,adjoint_comp,adjoint_adjoint]

theorem plane_trace : realTr (plane L) = dR F := by
  rw [plane,realTr_rect,LinearIsometry.adjoint_comp_self,realTr_one]

theorem restrictOp_small (V : Rot E) : ‖restrictOp L V‖ ≤ 1 := by
  rw [restrictOp]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    ((opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op V)).trans L.norm_toContinuousLinearMap_le))

theorem restrictOp_inner (V : Rot E) (x y : F) :
    ⟪restrictOp L V x,y⟫ = ⟪V (L x),L y⟫ := by
  rw [restrictOp,comp_apply,adjoint_inner_left]
  rfl

theorem partTrace_bound (V : Rot E) : |partTrace L V| ≤ 1 :=
  (tau_bound _).trans (restrictOp_small L V)

theorem plane_product (V : Rot E) :
    realTr (op V * plane L) = realTr (restrictOp L V) := by
  change realTr ((op V).comp (L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap))) = _
  rw [← comp_assoc,realTr_rect]; rfl

theorem plane_spin (V U : Rot E) :
    realTr (op V*spun (plane L) U) = realTr (restrictOp L (turn V U⁻¹)) := by
  rw [spun,adj_op_inv,← mul_assoc,realTr_comm _ (op U⁻¹),← mul_assoc,← map_mul op,
    ← mul_assoc,← map_mul op,plane_product,turn,inv_inv]

theorem scaled_part [Nontrivial F] (V U : Rot E) :
    tau (op V*spun (plane L) U) = dR F*(dR E)⁻¹ * partTrace L (turn V U⁻¹) := by
  rw [tau_eq,plane_spin,partTrace,tau_eq]
  have p : 0 < dR F := dR_pos
  field_simp

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Conjugating by the same short law transfers the average trace bias to an arbitrary weak input block of sufficient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem plane_loss (big : 6000001 ≤ t) {d r : ℝ} (d₀ : power t 293598 ≤ d)
    (r₀ : r ≤ power t 232900) :
    64*(r+1) ≤ d*(invPower t 6425/4) := by
  have g : 512*power t 232900*power t 6425 ≤ d := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by decide) (by norm_num)).trans d₀
  rw [invPower,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 4),← div_eq_mul_inv,
    le_div_iff₀ (power_pos big _)]
  linarith only [g,mul_le_mul_of_nonneg_right r₀ (power_pos big 6425).le,
    mul_le_mul_of_nonneg_right (power_one big 232900) (power_pos big 6425).le]

theorem mean_part [Nontrivial E] [Nontrivial F] (a : Law E)
    (w : |a.mean (fun U => tau (op V*spun (plane L) U)) -
      tau (op V) * tau (plane L)| ≤ 64*(dR Q+1)*(dR E)⁻¹)
    (error : 64*(dR Q+1) ≤ dR F*(ε/4)) (v : ε ≤ tau (op V)) :
    3*ε/4 ≤ a.mean (fun U => partTrace L (turn V U⁻¹)) := by
  simp only [scaled_part L] at w
  rw [expect_scale,tau_eq (plane L),plane_trace] at w
  have p : 0 < dR F*(dR E)⁻¹ := mul_pos dR_pos (inv_pos.mpr dR_pos)
  apply le_of_mul_le_mul_left _ p
  linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left v p.le,
    mul_le_mul_of_nonneg_right error (inv_pos.mpr (dR_pos (E := E))).le]

variable [DecidableEq (Rot E)]

/-- Independent input for the supplementary Gaussian proof. -/
structure PlaneTest (law : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (t q : ℕ) : Prop where
  nontrivial : Nontrivial E
  rank : finrank ℝ Q ≤ t^232900
  one : 1 ∈ D
  short : ∀ x ∈ law.atoms, x.2 ∈ D^(2*q)
  linear : ∀ {Z B : E →L[ℝ] E}, ‖Z‖ ≤ 1 → adjoint Z = Z → ‖B‖ ≤ 1 →
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹

omit [Finite I] in
theorem PlaneTest.part (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : invPower t 6425 ≤ tau (op V)) :
    3*invPower t 6425/4 ≤ law.mean (fun U => partTrace L (turn V U⁻¹)) := by
  let := d.nontrivial
  let : Nontrivial F := finrank_pos_iff.mp
    ((pow_pos (by omega : 0 < t) _).trans_le dim)
  have a : power t 293598 ≤ dR F := by unfold dR power; exact_mod_cast dim
  have b : dR Q ≤ power t 232900 := Nat.cast_le.mpr d.rank
  exact mean_part L law (d.linear (plane_small L) (plane_adj L) (norm_op V))
    (plane_loss big a b) v

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! One atom works for a sizeable proportion of a fixed family. This step uses a first moment only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem atom_high {f : Rot E → ℝ} (h : ε ≤ law.mean f) :
    ∃ u ∈ law.atoms, ε ≤ f u.2 := by
  have a : law.mean (fun U => -1*f U) ≤ -ε := by
    rw [expect_scale]; linarith
  obtain ⟨u,v,w⟩ := atom_witness a
  exact ⟨u,v,by linarith⟩

theorem many_above {D : Type} {s : Finset D} {f : D → ℝ}
    (u : ∀ i ∈ s, f i ≤ 1) (p : 0 ≤ δ)
    (a : (s.card:ℝ)*ε ≤ ∑ i ∈ s, f i) :
    ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i := by
  classical
  refine ⟨s.filter (fun i => δ ≤ f i),filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h : ∑ i ∈ s, f i ≤ ∑ i ∈ s, ((if δ ≤ f i then (1:ℝ) else 0) + δ) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith only [p,u i hi]
    next lo => exact (le_of_not_ge lo).trans (by rw [zero_add])
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul] at h
  linarith only [a,h]

omit [FiniteDimensional ℝ E] in
theorem many_means {D : Type} {s : Finset D} {f : D → Rot E → ℝ}
    (p : 0 ≤ δ) (u : ∀ i ∈ s, ∀ V, f i V ≤ 1)
    (a : ∀ i ∈ s, ε ≤ law.mean (f i)) :
    ∃ x ∈ law.atoms, ∃ b ⊆ s, (s.card:ℝ)*(ε-δ) ≤ b.card ∧ ∀ i ∈ b, δ ≤ f i x.2 := by
  have e : (s.card:ℝ)*ε ≤ law.mean (fun V => ∑ i ∈ s, f i V) := by
    rw [expect_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum a
  obtain ⟨x,v,h⟩ := atom_high e
  exact ⟨x,v,many_above (fun i hi => u i hi x.2) p h⟩

variable [DecidableEq (Rot E)]

omit [Finite I] in
theorem PlaneTest.many_parts (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : ∀ V ∈ a, invPower t 6425 ≤ tau (op V)) :
    ∃ U ∈ (relatives s₀ R)^(2*q), ∃ b ⊆ a, (a.card:ℝ)*(invPower t 6425/4) ≤ b.card ∧
      ∀ V ∈ b, invPower t 6425/2 ≤ partTrace L (turn V U⁻¹) := by
  have n := invPower_pos big 6425
  obtain ⟨x,u,b,sub,c,e⟩ := many_means (s := a) (f := fun V U => partTrace L (turn V U⁻¹))
    (law := law) (show 0 ≤ invPower t 6425/2 by positivity)
    (fun _ _ _ => (le_abs_self _).trans (partTrace_bound _ _))
    (fun V hv => d.part L big dim (v V hv))
  rw [show 3*invPower t 6425/4-invPower t 6425/2 = invPower t 6425/4 by ring] at c
  exact ⟨x.2,d.short _ u,b,sub,c,e⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A large family of words with high normalized trace on a prescribed weak block, with its final net and a common length budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem retain_loss (big : 6000001 ≤ t) {m n : ℕ}
    (le : (m:ℝ)*(invPower t 6425/4) ≤ n) : m ≤ 2^(t^535060)*n := by
  have p := power_pos big 6425
  rw [invPower,← mul_div_assoc,← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ p] at le
  have a : 4*power t 6425 ≤ tower t 535060 := by
    exact (power_gain big (by decide : 6425 < 6426) (by norm_num : (4:ℝ) ≤ 6000001)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  have b : (m:ℝ) ≤ tower t 535060*n := by
    linarith only [le,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)]
  unfold tower at b
  exact_mod_cast b

/-- A stronger bias and a smaller covering loss for the supplementary
Gaussian argument. These are separate hypotheses. -/
structure RichOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (intermediate t j)
  trace : ∀ V ∈ b, invPower t 6425 ≤ tau (op V)
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(2*t^535060)*b.card

structure PartOrbit (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E)) (t q j : ℕ)
    (a c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : a ⊆ D^(8*orbitLength t q j)
  apart : Apart a (intermediate t j)
  trace : ∀ V ∈ a, invPower t 6425/2 ≤ partTrace L V
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(3*t^535060)*a.card

omit [Finite I] in
theorem PlaneTest.part_orbit (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (extra : ∃ j b c, RichOrbit (relatives s₀ R) t q j b c)
    (dim : t^293598 ≤ finrank ℝ F) : ∃ j a c, PartOrbit L (relatives s₀ R) t q j a c := by
  obtain ⟨j,b,c,e⟩ := extra
  obtain ⟨U,u,a,sub,y,v⟩ := d.many_parts L big dim e.trace
  let f := fun V => turn V U⁻¹
  have h₀ : ∀ V ∈ a, ∀ W ∈ a, V ≠ W → intermediate t j < separation (f V) (f W) := by
    intro V z W w ne
    unfold f
    rw [separation_turn]
    exact e.apart V (sub z) W (sub w) ne
  refine ⟨j,a.image f,c,e.step,?_,Apart.image h₀,?_,e.net,?_⟩
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    have amp : q ≤ orbitLength t q j := by
      have g := orbit_poly big q j 0 (by decide)
      rw [pow_zero,one_mul] at g
      omega
    have sym := relatives_inv s₀ R
    have k := turn_word sym (e.words (sub z)) (word_inv sym u)
    exact pow_subset_pow_right (d.one) (by omega) k
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    exact v V z
  rw [Apart.card_image (dyadic_pos _ _).le h₀,show 3*t^535060 = 2*t^535060+t^535060 by omega,
    pow_add,mul_assoc]
  exact e.cost.trans (Nat.mul_le_mul_left _ (retain_loss big y))

theorem PartOrbit.nonempty {L : F →ₗᵢ[ℝ] E} (h : PartOrbit L D t q j a c) (one : 1 ∈ D) :
    a.Nonempty := by
  have d := card_pos.mpr (h.net.nonempty ⟨1,one_mem_pow one⟩)
  by_contra z
  have e := h.cost
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,mul_zero] at e
  exact d.not_ge e

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
