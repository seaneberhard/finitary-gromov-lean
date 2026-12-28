/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFifthScores
public import PowerGap.FourierPadEnd
public import PowerGap.CorrectUnit
public import PowerGap.ScreenCard
public import PowerGap.RotationDistance
public import PowerGap.BridgeMean
public import PowerGap.PowerQuiet
public import PowerGap.RankAllowance
public import PowerGap.ConjugateMoments
public import PowerGap.DiscReturnRadius
public import PowerGap.DiscOrders
public import PowerGap.DiscGood

/-! FrontThirtyFifthPhaseUnit -/

/-! A nearly scalar power on a large subspace is close there to a unit complex scalar. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem even_scalar (s : ScalarList J K) (j : Imaginary J) (u : LineScalar J K N) :
    ∃ z : ℂ, evenPart J N = scaleMatrix J z := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  refine ⟨⟨a,b⟩,?_⟩
  have w : J*K*J = K := by
    rw [mul_assoc,(scalar_cases s).2.2,mul_neg,← mul_assoc,j.square,neg_one_mul,neg_neg]
  have e : J*(J*K)*J = J*K := by rw [mul_assoc,w]
  simp only [evenPart,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_one,e,w,j.square,neg_one_mul]
  module

theorem even_near (j : Imaginary J) (c : Commute J M) (v : Commute P.starProjection J)
    (a : ‖(M-N)*P.starProjection‖ ≤ ε) :
    ‖(M-evenPart J N)*P.starProjection‖ ≤ ε := by
  have h : J*M*J = -M := by rw [c.eq,mul_assoc,j.square,mul_neg_one]
  have e : (M-evenPart J N)*P.starProjection =
      (2:ℝ)⁻¹ • ((M-N)*P.starProjection + -(J*((M-N)*P.starProjection)*J)) := by
    rw [mul_assoc J _ J,mul_assoc (M-N),v.eq,← mul_assoc (M-N),← mul_assoc J,
        ← mul_assoc J,mul_sub J M,sub_mul (J*M) (J*N),h,evenPart]
    simp only [sub_mul,smul_mul_assoc,add_mul,neg_mul]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  have w : ‖J*((M-N)*P.starProjection)*J‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) j.norm).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) j.norm).trans a)))
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans ?_
  rw [norm_neg]
  linarith only [w,a]

theorem complex_scalar [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (b : ‖N‖ ≤ 1) (c : Commute J M) (v : Commute P.starProjection J)
    (a : ‖(M-N)*P.starProjection‖ ≤ ε) :
    ∃ z : ℂ, (J = 0 → z.im = 0) ∧ ‖z‖ ≤ 1 ∧ ‖(M-scaleMatrix J z)*P.starProjection‖ ≤ ε := by
  by_cases h : J = 0
  · subst J
    have k : K = 0 := by
      rcases s with s|s|s
      · exact s.2
      · exact s.2
      exact False.elim (by simpa using s.1.square)
    subst K
    obtain ⟨x,y,z,w,rfl⟩ := u
    refine ⟨(x:ℂ),fun _ => Complex.ofReal_im _,?_,?_⟩
    · simpa [norm_smul] using b
    simpa [scaleMatrix] using a
  have j := (scalar_cases s).1.resolve_left h
  obtain ⟨z,g⟩ := even_scalar s j u
  have e := j.even_bound b
  rw [g] at e
  refine ⟨z,fun h' => (h h').elim,?_,by rw [← g];exact even_near j c v a⟩
  apply le_of_sq_le_sq _ zero_le_one
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [← norm_gram,scale_gram j,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)] at f
  exact f

theorem scalar_phase [Nontrivial E] (s : ScalarList J K)
    (pos : 0 < finrank ℝ P) (u : LineScalar J K N)
    (b : ‖N‖ ≤ 1) (c : Commute J (op (X^r))) (v : Commute P.starProjection J)
    (a : ‖(op (X^r)-N)*P.starProjection‖ ≤ ε) (d : 2*ε ≤ δ) :
    Spectrum.Plane.ScalarOn P J X r δ := by
  obtain ⟨z,rz,bz,g⟩ := complex_scalar s u b c v a
  let L := scaleMatrix J z
  have approx (x : P) : ‖op (X^r) x-L x‖ ≤ ε*‖x‖ := by
    have h := (( (op (X^r)-L)*P.starProjection ).le_opNorm (x:E)).trans
      (mul_le_mul_of_nonneg_right g (norm_nonneg _))
    rw [mul_apply_eq_comp,starProjection_mem_subspace_eq_self,sub_apply] at h
    exact h
  let e : Fin (finrank ℝ P) := ⟨0,pos⟩
  let f := stdOrthonormalBasis ℝ P
  have w := approx (f e)
  have l := (L.le_opNorm (f e:E)).trans
    (mul_le_mul_of_nonneg_right (scale_bound (scalar_cases s).1 z) (norm_nonneg _))
  have y := norm_sub_norm_le (op (X^r) (f e)) (L (f e))
  have m : ‖op (X^r) (f e)‖ = 1 := ((X^r).norm_map _).trans (f.orthonormal.norm_eq_one e)
  rw [m] at y
  rw [f.orthonormal.norm_eq_one,mul_one] at w
  rw [show ‖(f e:E)‖ = 1 from f.orthonormal.norm_eq_one e,mul_one] at l
  have h : ‖L-scaleMatrix J (unitPhase z.arg)‖ ≤ ε := by
    refine (scale_difference (scalar_cases s).1 z _).trans ?_
    rw [unitPhase_error,abs_of_nonpos (sub_nonpos.mpr bz)]
    linarith only [w,l,y]
  refine ⟨unitPhase z.arg,unitPhase_norm _,fun h' => unitPhase_real (rz h'),?_⟩
  intro x
  have i := ((L-scaleMatrix J (unitPhase z.arg)).le_opNorm (x:E)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_apply] at i
  have t := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (approx x) i)
  simp only [scaleMatrix,add_apply,smul_apply,one_apply_eq_self] at t
  refine t.trans ?_
  change ε*‖x‖+ε*‖x‖ ≤ δ*‖x‖
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right d (norm_nonneg _)

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthDetectRebase -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! The first short resonance, with a separate hypothesis only at high returns. -/

section
open Filter
open scoped BigOperators
open Sketch

open scoped ComplexConjugate Classical

open Sketch.Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {D : Finset (Rot E)} {Q H r q : ℕ} {ε θ : ℝ} {w : Labels E → ℂ}

structure ReturnRule (J : E →L[ℝ] E) (H Q : ℕ) (ε : ℝ) (V : Rot E) : Prop where
  central : Commute J (op V)
  flat : ∀ j ≤ Q, 1/100 < bias J (V^j) → FlatPowers J (V^j) H ε

def ReturnFamily {I : Type} (J : E →L[ℝ] E) (H Q : ℕ) (ε : ℝ) (S : Finset I)
    (f : I → Rot E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ReturnRule J H Q ε ((f x)⁻¹*f y)

theorem detect_first (a : ReturnRule J H Q ε V)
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
  refine ⟨r,by omega,rq,p.moments ?_ (a.flat r rq h)⟩
  intro j jp hj
  exact le_of_not_gt fun g => hj.not_ge (min'_le u j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))

end

/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! The order detector evaluated on relative products. -/

section
open Filter
open scoped BigOperators
open Sketch

open scoped ComplexConjugate Classical

open Sketch.Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {H Q N m t : ℕ} {ε a θ : ℝ} {D : Finset (Rot E)}
variable [Nontrivial E] {I : Type} {W : Submodule ℝ (I → ℝ)}

theorem detect_matrix (w : Spectrum.Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q ε ((f i)⁻¹ * f j))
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
  obtain ⟨r,lo,hi,mom⟩ := detect_first (safe i j) (phase i j)
    (thin i j e) hit
  exact detector_small _ _ _ w.count w.pos w.half w.long w.good lo hi mom w.low w.room

end

/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! A rank certificate for the order detector with returns. -/

section
open Filter
open scoped BigOperators
open Sketch

open scoped ComplexConjugate Classical

open Sketch.Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}
theorem detect_rank [Fintype I] (w : Spectrum.Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q ε ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (deg : orderDegree N t Q m ≤ M) (kp : 0 < k) (decay : a^N ≤ u^k)
    (pair : ∀ i j, i ≠ j → 2*|⟪v i,v j⟫| ≤ u ∨ Resonance J Q ((f i)⁻¹*f j))
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(u^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  obtain ⟨T,mem,diag,bound,hit⟩ := detect_matrix w s f safe thin one rows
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

end

/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Cardinality from rank with a separate return condition. -/

section
open Filter
open scoped BigOperators
open Sketch

open scoped ComplexConjugate Classical

open Sketch.Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

set_option exponentiation.threshold 4000000000
theorem detect_card {i j l r : ℕ} (big : 6000001 ≤ t)
    (w : Spectrum.Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K)
    (S : Finset I) (f : I → Rot E) (safe : ReturnFamily J H Q ε S f) (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+r ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i+i))
    (deg : orderDegree N t Q m ≤ finrank ℝ E*t^r)
    (decay : a^N ≤ invPower t (i+1)^(finrank ℝ E*t^j))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J Q ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have tp : 0 < t := by omega
  have dp : 0 < finrank ℝ E := finrank_pos
  have small := filter_small big dp dim size deg room cap angle
  have h := detect_rank w s (fun x : S => f x) (fun x y => safe x x.property y y.property)
    (fun x y e => thin x x.property y y.property (fun l => e (Subtype.ext l)))
    (fun x => v x) (fun x => unit x x.property) le_rfl (by positivity) decay
    (fun x y e => (pair x x.property y y.property (fun l => e (Subtype.ext l))).imp_left
      (fun g => (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
        (invPower_gain big (by omega) (by norm_num)))) small
  rw [Fintype.card_coe] at h
  exact h.trans (filter_price big dp dim size deg room cap hi)

end

/-! Comparing the exponential gain and the inverse-power target in the order filter. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

open Sketch.Spectrum

theorem detect_decay (big : 6000001 ≤ t) (span : 3+j ≤ l+k)
    (cap : n ≤ 10000000) (d : ℕ) :
    (tower t l)⁻¹^(d*t^k) ≤ invPower t n^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big cap 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [mul_left_comm,← pow_add,mul_left_comm (t^l),← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) span)

end

/-! Using a larger base to cover the full dimension and cutoff. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open Sketch.Spectrum

omit [DecidableEq (Rot E)] in
theorem detect_scale [FiniteDimensional ℝ F] [Nontrivial E]
    (big : 6000001 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (2^(t^944000)) (t^751000) (invPower t 1200) s' f)
    (thin : ThinFamily s' f J)
    (v : I → F) (unit : ∀ i ∈ s', ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^2764815)
    (pair : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → |⟪v x,v y⟫| ≤ invPower t 879015 ∨
      Resonance J (t^751000) ((f x)⁻¹*f y)) :
    s'.card ≤ 2^(finrank ℝ E*t^1006795) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have q : t^751000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 250000) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  have d := degree_price big (le_refl (t^751000)) (finrank ℝ E) 250000
  exact detect_card (i:=879013) (j:=1006791) big w s s' f safe thin v unit dim size
    (by decide : 2+(250000+751000+19) ≤ 1006791) (by decide) (by decide) (by decide) d
    (detect_decay big (by decide) (by decide) _) pair

end

/-! Less expensive detector for the clique test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open Sketch.Spectrum

omit [DecidableEq (Rot E)] in
theorem detect_resonant [Nontrivial E]
    (big : 6000001 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (2^(t^944000)) (t^493000) (invPower t 1200) s' f)
    (thin : ThinFamily s' f J)
    (dim : finrank ℝ E ≤ t^3000001)
    (pair : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → Resonance J (t^493000) ((f x)⁻¹*f y)) :
    s'.card ≤ 2^(finrank ℝ E*t^493128) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have q : t^493000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 100) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  have d := degree_price big (le_refl (t^493000)) (finrank ℝ E) 100
  have size : finrank ℝ ℝ ≤ finrank ℝ E*t^493124 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  exact detect_card (i:=10) (j:=493124) big w s s' f safe thin (fun _ => (1:ℝ))
    (fun _ _ => norm_one) dim size
    (by decide : 2+(100+493000+19) ≤ 493124) (by decide) (by decide) (by decide) d
    (detect_decay big (by decide) (by decide) _)
    (fun x u y v ne => Or.inr (pair x u y v ne))

end

/-! Translating the two bounds back from the twentieth power of the base. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open Sketch.Spectrum

theorem rebase_inv (t k : ℕ) : invPower (t^27) k = invPower t (27*k) := by
  rw [invPower,invPower,power,power,pow_mul]

theorem detect_pair [FiniteDimensional ℝ F] [Nontrivial E]
    (big : 120000000 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t 25488000) (t^20277000) (invPower t 32400) s' f)
    (thin : ThinFamily s' f J)
    (v : I → F) (unit : ∀ i ∈ s', ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^74650000) (size : finrank ℝ F ≤ finrank ℝ E*t^74650000)
    (large : 2^(finrank ℝ E*t^27183465) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^20277000) ((f x)⁻¹*f y) ∧
      invPower t 23733405 < |⟪v x,v y⟫| := by
  have d : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! h
  apply large.not_ge
  have r : finrank ℝ E ≤ (t^27)^3000001 := by
    rw [← pow_mul]
    exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have w := detect_scale d s s' f (by rw [← pow_mul,← pow_mul,rebase_inv]; exact safe)
    thin v unit r (by
      rw [← pow_mul]
      exact size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))))
  rw [← pow_mul,← pow_mul,rebase_inv] at w
  apply w
  intro x u y v ne
  exact or_iff_not_imp_right.mpr (h x u y v ne)

theorem detect_hit [Nontrivial E]
    (big : 120000000 ≤ t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t 25488000) (t^13311000) (invPower t 32400) s' f)
    (thin : ThinFamily s' f J) (dim : finrank ℝ E ≤ t^74650000)
    (large : 2^(finrank ℝ E*t^13314456) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^13311000) ((f x)⁻¹*f y) := by
  have d : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! h
  apply large.not_ge
  have r : finrank ℝ E ≤ (t^27)^3000001 := by
    rw [← pow_mul]
    exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have w := detect_resonant d s s' f (by rw [← pow_mul,← pow_mul,rebase_inv]; exact safe)
    thin r (by rw [← pow_mul]; exact h)
  rw [← pow_mul] at w
  exact w

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthDetectStart -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A maximal family with no immediate returns. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem return_net [Nontrivial E] (s : ScalarList J K) (D : Finset (Rot E)) :
    ∃ A ⊆ D, ThinFamily A id J ∧ ∀ X ∈ D, ∃ Y ∈ A, 1/100 < bias J (Y⁻¹*X) := by
  let test (a : Finset (Rot E)) := ThinFamily a id J
  have ok : (D.powerset.filter test).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [test,ThinFamily]⟩⟩
  obtain ⟨a,ha,m⟩ := exists_max_image _ Finset.card ok
  obtain ⟨p,q⟩ := mem_filter.mp ha
  have r := mem_powerset.mp p
  refine ⟨a,r,q,?_⟩
  intro X x
  by_contra! low
  have h : X ∉ a := by
    intro e
    have k := low X e
    rw [inv_mul_cancel,bias,map_one,ctau_one (field_skew s).1,norm_one] at k
    norm_num at k
  have b : insert X a ∈ D.powerset.filter test := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset x r),?_⟩
    intro Y y Z z n
    rcases mem_insert.mp y with rfl|u <;> rcases mem_insert.mp z with rfl|v
    · exact (n rfl).elim
    · have g := bias_reverse s (Z⁻¹*Y)
      rw [mul_inv_rev,inv_inv] at g
      exact g.le.trans (low _ v)
    · exact low _ u
    exact q _ u _ v n
  have a₀ := m _ b
  rw [card_insert_of_notMem h] at a₀
  omega

end

/-! A uniformly separated return cluster embeds at constant resolution in the complex disc. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem return_metric [Nontrivial E] (s : ScalarList J K)
    (h : 1-bias J X ≤ 1/10^28) (k : 1-bias J Y ≤ 1/10^28) :
    separation X Y ≤ 2/10^12+‖rotTrace J X-rotTrace J Y‖ := by
  have d (V : Rot E) (b : 1-bias J V ≤ 1/10^28) :
      ‖point V-frame (scaleMatrix J (rotTrace J V))‖ ≤ 1/10^12 := by
    change ‖frame (op V)-_‖ ≤ _
    rw [← frame_sub]
    apply le_of_sq_le_sq _ (by norm_num)
    change ‖frame (deviation J V)‖^2 ≤ _
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1)]
  let w (U : Rot E) := frame (scaleMatrix J (rotTrace J U))
  have c : ‖w X-w Y‖ ≤ ‖rotTrace J X-rotTrace J Y‖ := by
    unfold w
    rw [← frame_sub]
    exact (frame_small _).trans (scale_difference (scalar_cases s).1 _ _)
  have a := norm_sub_le_norm_sub_add_norm_sub (point X) (w X) (point Y)
  have b := norm_sub_le_norm_sub_add_norm_sub (w X) (w Y) (point Y)
  rw [norm_sub_rev (w Y)] at b
  change ‖point X-point Y‖ ≤ _
  linarith only [a,b,c,d _ h,d _ k]

theorem return_cap [Nontrivial E] (s : ScalarList J K) (sep : HSSeparated D (1/10^11))
    (h : ∀ X ∈ D, 1-bias J (Z⁻¹*X) ≤ 1/10^28) : D.card ≤ 2^84 := by
  let u (X : Rot E) := rotTrace J (Z⁻¹*X)
  have a (X : Rot E) (_ : X ∈ D) : ‖u X‖ ≤ 1 := rotTrace_bound s _
  have b (X : Rot E) (x : X ∈ D) (Y : Rot E) (y : Y ∈ D) (n : X ≠ Y) :
      1/10^12+1/10^12 ≤ ‖u X-u Y‖ := by
    have v := return_metric s (h X x) (h Y y)
    rw [separation_left] at v
    have l : 1/10^11 < separation X Y := sep _ x _ y n
    unfold u
    linarith only [v,l]
  have g := ball_count D u (l:=42) (by norm_num : (0:ℝ) < 1/10^12) (by norm_num) a b
  rw [Complex.finrank_real_complex] at g
  exact g

end

/-! The high-bias hypothesis and its consequences for short families. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def HighLaw (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 150000*n), 1/100 < bias J X → 1-bias J X ≤ 1/10^28

structure FamilyRules (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop where
  first : ∀ Y ∈ A, ∀ X ∈ A, 1/100 < bias J (Y⁻¹*X) → 1-bias J (Y⁻¹*X) ≤ 1/10^28
  safe : ReturnFamily J (heightN t 25488000) (t^20277000) (invPower t 32400) A id

omit [DecidableEq (Rot E)]

theorem FamilyRules.restrict (h : FamilyRules J t A₁) (a : A₂ ⊆ A₁) :
    FamilyRules J t A₂ :=
  ⟨fun _ u _ v => h.first _ (a u) _ (a v),fun _ u _ v => h.safe _ (a u) _ (a v)⟩

theorem FamilyRules.thin [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11)) :
    ∃ B ⊆ A₁, ThinFamily B id J ∧ A₁.card ≤ B.card*2^84 := by
  obtain ⟨A,a,b,c⟩ := return_net s A₁
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => 1/100 < bias J (V⁻¹*X)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  have f (V : Rot E) (v : V ∈ A) : (C V).card ≤ 2^84 := by
    have u : C V ⊆ A₁ := filter_subset _ _
    exact return_cap (Z:=V) s (fun _ x _ y => e _ (u x) _ (u y))
      (fun _ x => h.first V (a v) _ (u x) (mem_filter.mp x).2)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum f).trans_eq (by rw [sum_const,smul_eq_mul])

end

/-! Small changes of radius inside the chosen interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem move_index (big : 120000000 ≤ t) (l : 3 ≤ j) (v : j < k)
    (m : b₀ ≤ t^i₀) (o : i₀ ≤ t^2) (n : ℕ) :
    b₀*(heightN t j*n) ≤ heightN t k*n := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right n ?_
  refine (Nat.mul_le_mul_right _ (height_poly big m o l)).trans ?_
  rw [← sq]
  exact height_raise big v (by omega)

omit [FiniteDimensional ℝ E] in
theorem range_pair (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (l : 3 ≤ j) (v : j < k)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (y : Y ∈ normalRange D T q (heightN t j*n)) :
    X⁻¹*Y ∈ normalRange D T q (heightN t k*n) := by
  refine range_le one ?_ (range_mul one (range_inv sym x) y)
  rw [← two_mul]
  exact move_index big l v (by rw [pow_one]; omega : 2 ≤ t^1) (one_le_pow₀ (by omega)) _

end

/-! A common power range for all pairs, conditional on the high-bias dichotomy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Platform.mid (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (l : j ≤ 240000) : heightN t j*n ≤ heightN t 26748277 :=
  (Nat.mul_le_mul_right n (height_le big l)).trans
    (v.1.span.trans (height_le big (by decide)))

theorem Platform.rules (v : Platform (relatives s B) T t n
      (reachField η (tower t 26789110)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26789110)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26789110))
      (heightN t 140000*n)) :
    FamilyRules J t G₀ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have a (X : Rot E) (x : X ∈ G₀) (Y : Rot E) (y : Y ∈ G₀) :=
    range_pair b o (relatives_inv s B) (by decide : 3 ≤ 140000) (by decide : 140000 < 145000)
      (u x) (u y)
  constructor
  · exact fun X x Y y => h _ (range_le o
      (Nat.mul_le_mul_right n (height_le b (by decide : 145000 ≤ 150000))) (a X x Y y))
  intro X x Y y
  have r := a X x Y y
  refine ⟨word_central z.left (in_range.mp r).1,?_⟩
  intro i i₀ hit
  have k : 20277000 ≤ t^2 := by
    exact le_trans (by omega : 20277000 ≤ t) (Nat.le_self_pow (by decide) _)
  have g := range_le o (move_index b (by decide : 3 ≤ 145000) (by decide : 145000 < 150000)
    i₀ k n) (range_pow o r i)
  exact v.flat m z g (v.mid b (by decide)) (h _ g hit)

end

/-! Unit vectors for the trace restricted to the large subspace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

def scaledPoint (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  ‖frame P.starProjection‖⁻¹ • frame M

theorem scaled_factor (P : Submodule ℝ E) : ‖frame P.starProjection‖^2=tau P.starProjection := by
  rw [frame_square,proj_adj,proj_sq]

theorem scaled_unit (h : 0 < tau P.starProjection) (X : Rot E) :
    ‖scaledPoint P (op X*P.starProjection)‖ = 1 := by
  have d : ‖frame P.starProjection‖ ≠ 0 := fun e => by
    rw [← scaled_factor,e] at h
    norm_num at h
  rw [scaledPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    frame_left,inv_mul_cancel₀ d]

theorem scaled_dot (P : Submodule ℝ E) (M N : E →L[ℝ] E) :
    ⟪scaledPoint P M,scaledPoint P N⟫ =
      (tau P.starProjection)⁻¹*⟪frame M,frame N⟫ := by
  have f {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (x y : G) (r : ℝ) :
      ⟪r⁻¹ • x,r⁻¹ • y⟫ = (r^2)⁻¹*⟪x,y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow]
  rw [← scaled_factor]
  exact f (frame M) (frame N) _

theorem scaled_pair [Nontrivial E] (P : Submodule ℝ E) (X Y : Rot E) :
    ⟪scaledPoint P (op X*P.starProjection),scaledPoint P (op Y*P.starProjection)⟫ =
      (tau P.starProjection)⁻¹*tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [scaled_dot,frame_inner,transpose_mul,proj_adj,adj_op_inv,← mul_assoc,
    tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,mul_assoc,← map_mul]

theorem scaled_square (P : Submodule ℝ E) (D : Finset (Rot E)) :
    ‖scaledPoint P (lead P D)‖^2 = (tau P.starProjection)⁻¹ * level P D := by
  rw [← real_inner_self_eq_norm_sq,scaled_dot,real_inner_self_eq_norm_sq (frame (lead P D))]
  rfl

theorem scaled_mean [Nontrivial E] (P : Submodule ℝ E) (D : Finset (Rot E)) :
    (𝔼 X ∈ D, ⟪scaledPoint P (op X*P.starProjection), scaledPoint P (lead P D)⟫)
      = ‖scaledPoint P (lead P D)‖^2 := by
  simp_rw [scaled_dot]
  rw [← Finset.mul_expect,score_center,scaled_square]

end

/-! Starting from the angular rank test, with the projected trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open Sketch.Spectrum

theorem projected_mass [Nontrivial E] (big : 120000000 ≤ t)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) : 1/2 ≤ tau P.starProjection := by
  have h := invPower_tiny (by omega : 6000001 ≤ t) (by decide : 1 ≤ 70000)
  rw [invPower,power,Nat.cast_pow] at h
  exact le_trans (by linarith only [h]) (projection_lower r (by omega))

theorem start_count {d : ℕ} (big : 120000000 ≤ t) (p : 0 < d) :
    2^(d*t^27183465)*2^84 ≤ 2^(d*t^27187899) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 27183465+1 ≤ 27187899))
  rw [pow_succ,← mul_assoc] at a
  have l : 0 < d*t^27183465 := Nat.mul_pos p (pow_pos (by omega) _)
  exact le_trans (by nlinarith only [l, big]) a

theorem FamilyRules.start [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74650000)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (size : 2^(finrank ℝ E*t^27187899) < A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^20277000) (X⁻¹*Y) ∧
      invPower t 23733406 ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨B,a,b,c⟩ := h.thin s e
  have l := projected_mass big r
  have v := lt_of_lt_of_le (lt_of_le_of_lt (start_count big finrank_pos) size) c
  have u : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^74650000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ dim
  obtain ⟨X,x,Y,y,_,d,f⟩ := detect_pair big s B id (h.restrict a).safe b
    (fun U => scaledPoint P (op U*P.starProjection))
    (fun U _ => scaled_unit (lt_of_lt_of_le (by norm_num) l) U) dim u
    (Nat.lt_of_mul_lt_mul_right v)
  refine ⟨X,a x,Y,a y,d,?_⟩
  have p : 0 < tau P.starProjection := by linarith only [l]
  rw [scaled_pair,abs_mul,abs_of_pos (inv_pos.mpr p),lt_inv_mul_iff₀ p] at f
  have w : 6000001 ≤ t := by omega
  have g := invPower_gain w (by decide : 23733405 < 23733406) (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [g,f,mul_le_mul_of_nonneg_right l (invPower_pos w 23733405).le]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSelectEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A high projected mean gives a whole clique of pairs with high projected trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open Sketch.Spectrum

def allCost (d t i : ℕ) :=
  t^(i+1)*(t^(i+1)*(2^(d*t^6196608)*2^84+1)^(t^(i+1)))

theorem projected_clique [Nontrivial E] (big : 120000000 ≤ t) (ne : G₀.Nonempty)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : invPower t i₀ ≤ level P G₀)
    (l : allCost (finrank ℝ E) t i₀ ≤ G₀.card) :
    ∃ F ⊆ G₀, 2^(finrank ℝ E*t^6196608)*2^84 < F.card ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y →
        invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  have p : 0 < tau P.starProjection := lt_of_lt_of_le (by norm_num) (projected_mass big r)
  have up := (le_abs_self _).trans ((tau_bound _).trans P.starProjection_norm_le)
  have v : 6000001 ≤ t := by omega
  have a := invPower_gain v (by omega : i₀ < i₀+1) (by norm_num : (9:ℝ) ≤ 6000001)
  have e : 8*(((t^(i₀+1):ℕ):ℝ))⁻¹ < ‖scaledPoint P (lead P G₀)‖^2 := by
    rw [scaled_square]
    change 8*invPower t (i₀+1) < _
    have c : level P G₀ ≤ (tau P.starProjection)⁻¹*level P G₀ :=
      le_mul_of_one_le_left (level_nn _ _) (one_le_inv₀ p |>.mpr up)
    linarith only [c,h,a,invPower_pos v (i₀+1)]
  obtain ⟨F,o,m,b⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun X _ => scaled_unit p X) (scaled_mean P G₀) e l
  refine ⟨F,o,m,?_⟩
  intro X x Y y n
  have s := b _ x _ y n
  rw [scaled_square,scaled_pair,mul_div_assoc] at s
  have d := lt_of_mul_lt_mul_left s (inv_pos.mpr p).le
  exact le_trans (by linarith only [a,d,h,invPower_pos v (i₀+1)]) (le_abs_self _)

/-- The second test only has to separate thin families in the earlier window. -/
def CanRepeat (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop :=
  ∀ B ⊆ A, ReturnFamily J (heightN t 25488000) (t^4792500) (invPower t 32400) B id →
    ThinFamily B id J → 2^(finrank ℝ E*t^6196608) < B.card →
    ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ ¬ Resonance J (t^15660000) (X⁻¹*Y)

theorem FamilyRules.short (h : FamilyRules J t A₁) (big : 120000000 ≤ t) :
    ReturnFamily J (heightN t 25488000) (t^4792500) (invPower t 32400) A₁ id := by
  intro X x Y y
  have a := h.safe X x Y y
  exact ⟨a.central,fun j hj => a.flat j (hj.trans (Nat.pow_le_pow_right (by omega) (by decide)))⟩

theorem FamilyRules.more [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (rep : CanRepeat J t A₁)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (ne : A₁.Nonempty) (level₀ : invPower t i₀ ≤ level P A₁)
    (l : allCost (finrank ℝ E) t i₀ ≤ A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^15660000) (X⁻¹*Y) ∧
      invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨F,o,m,b⟩ := projected_clique big ne r level₀ l
  obtain ⟨B,u,v,w⟩ := (h.restrict o).thin s (fun _ x _ y => e _ (o x) _ (o y))
  obtain ⟨X,x,Y,y,n,f⟩ := rep B (u.trans o) ((h.restrict (u.trans o)).short big) v
    (Nat.lt_of_mul_lt_mul_right (m.trans_le w))
  exact ⟨X,o (u x),Y,o (u y),f,b _ (u x) _ (u y) n⟩

end

/-! The cost of the clique fits in half the initial entropy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem clique_bill (d n : ℕ) :
    n*(n*(2^d*2^84+1)^n) ≤ 2^((d+87)*n) := by
  have a : 2^d*2^84+1 ≤ 2^(d+85) := by
    rw [← pow_add,show d+85=d+84+1 by omega,pow_succ 2 (d+84)]
    have e : 0 < 2^(d+84) := by positivity
    omega
  have e : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul e (Nat.mul_le_mul e (Nat.pow_le_pow_left a _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1;ring)

theorem clique_cost {i H : ℕ} (big : 120000000 ≤ t) (p : 0 < d)
    (s : d*t^27187900 ≤ H) (l : i ≤ 20983292) : allCost d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^6196608 := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^6196608+87 ≤ d*t^(6196608+1) := by
    rw [pow_succ t 6196608,← mul_assoc]
    nlinarith only [big,b]
  refine (clique_bill _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ u) (show 2 ≤ t by omega)).trans ?_
  rw [mul_assoc d,← pow_add,mul_assoc d,← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans s

end

/-! Short relative words with a nonzero projected signal and no early return. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open Sketch.Spectrum

def Signal (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E) (t n q j k o : ℕ) : Prop :=
  ∃ X ∈ normalRange D T q (heightN t j*n), ¬ Resonance J (t^(o+o)) X ∧
    invPower t k ≤ |tau (P.starProjection*op X)|

theorem Platform.signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 26789110)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26789110))) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26789110)) 100 23733406 10138500 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨C,u,e,w⟩ := m.initial z
  have a := (u.trans (range_letter o (m.words.trans (pow_subset_pow_right o z.short_to_law)))).trans
    (range_le o (Nat.mul_pos (height_pos t 50) v.1.pos))
  have r := v.rules m z h (a.trans (range_le o
    (Nat.mul_le_mul_right n (height_le z.big (by decide : 50 ≤ 140000)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.start z.units e z.big z.dim v.2.1.rk w
  exact ⟨_,range_pair z.big o (relatives_inv s B) (by decide) (by decide) (a x) (a y),f,g⟩

theorem Platform.repeat_signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 26789110)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26789110)))
    (rep : CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26789110)) (heightN t 140000*n)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26789110))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : k ≤ 20983292) (lo : 3 ≤ j) (hi : j ≤ 140000) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26789110)) (j+1) (k+1) 7830000 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  have rep₀ : CanRepeat J t G₀ := fun B l => rep B (l.trans (u.trans
    (range_le o (Nat.mul_le_mul_right n (height_le z.big hi)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.more z.units e z.big rep₀ v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((clique_cost z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end

/-! Keeping the actual subset of the original conjugacy class. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Retain (A : Finset (Rot E)) (X : Rot E) (P : Submodule ℝ E) (t H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧ ∀ j : ℕ, k+k+1 ≤ w+(j+2) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      2^(H/2) ≤ C.card ∧ invPower t (j+3) ≤ level P C

theorem Platform.retain [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Retain A₁ X P t (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed big one pair.small.sub sub ne lo h
  have l := (invPower_mono tp (by omega : k+k+1 ≤ 90000000)).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (rounds_length tp rate.room) rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans sub,sep,unpack_size r ((a.trans b).trans y),odds_lower tp p f⟩

end

/-! The retained set respects the shorter input scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem RangePair.kept (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (lo : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t (l+1)*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t l)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

def Advance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 130000 → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i ≤ 20983289, k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4) 7830000

end

/-! Returning from a projected level increment to a short word. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Platform.advance (v : Platform (relatives s B) T t n
      (reachField η (tower t 26789110)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26789110)))
    (rep : CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26789110)) (heightN t 140000*n)))
    (g : ProbeSpace t) (rate : Rate b₀ w e) (pay : CountAt (relatives s B) T η t j b₀) :
    Advance (relatives s B) T J P t n (reachField η (tower t 26789110)) j w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  intro l lo hi X x light k low u
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26746114 ≤ 26751610))
  have r := Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 200000))) x
  obtain ⟨j₀,t₀⟩ := v.retain z.big g one sym rate y low u sub sep p
  refine ⟨j₀,?_⟩
  intro i b c
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀ i c
  exact v.repeat_signal m z h rep (a.kept z.big one sym lo x q₁) q₂ q₃ q₄
    (by omega) (by omega) (by omega)

end

/-! Initial pair and three trace choices under the high-bias and renewal hypotheses. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Selection (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  Signal D T J P t n q 100 23733406 10138500 ∧
  Advance D T J P t n q 20277000 26499600 ∧
  Advance D T J P t n q 15660000 20976600 ∧
  Advance D T J P t n q 13311000 17757500 ∧
  Advance D T J P t n q 7620000 9958700

theorem FieldData.selection [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 26789110)) Q P μ A C ∧
      TwoGains (relatives s B) T P t n (reachField η (tower t 26789110)) (Nat.log 2 A.card) ∧
      expandAt t*n ≤ heightN t 26746112 ∧
      (HighLaw (relatives s B) T J t n (reachField η (tower t 26789110)) →
        CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26789110)) (heightN t 140000*n)) →
        Selection (relatives s B) T J P t n (reachField η (tower t 26789110))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,m,l,h⟩ := z.counts g old a cp b
  obtain ⟨n,P,μ,A,C,small,v⟩ := m.platform z g
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,⟨v.amplify z.big g one sym rate_peak (m.peak_count z g cp b),
    v.amplify z.big g one sym rate_middle h⟩,small,fun k rep => ⟨v.signal m z k,
    v.advance m z k rep g rate_first (m.first_count z g cp b),
    v.advance m z k rep g rate_long l,
    v.advance m z k rep g rate_peak (m.peak_count z g cp b),
    v.advance m z k rep g rate_middle h⟩⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPowerLight -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! An allowance of degree six thousand for the projected sum of squares. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem light_six (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^8750) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^8750 ≤ (t:ℝ)^10000 := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^8750)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by decide)
  have b : dR E*(t:ℝ)^10000 ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

theorem light_complement (s : ProbeSpace t)
    (g : (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E) :
    dR E-realTr P.starProjection ≤ 1/10^24/4*dR E := by
  have p : (4:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 4*10^24 ≤ t)
  have h : (4:ℝ)*10^24 ≤ (t:ℝ)^70000 := p.trans
    (le_self_pow₀ (by linarith only [p]) (by decide))
  rcases le_total 0 (dR E-realTr P.starProjection) with l|l
  · linarith only [g,mul_le_mul_of_nonneg_left h l]
  exact l.trans (mul_nonneg (by norm_num) (dR_nonneg E))

end

/-! A polynomial number of powers inside one increment of the height index. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def orderCap (t o : ℕ) := t^(o+o)
def orderTime (t o : ℕ) := orderCap t o ^ 757662

theorem order_small (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) : orderCap t o ≤ (t^27)^757661 := by
  rw [orderCap,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem order_bound (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) {i r : ℕ} (lo : 3 ≤ j) (v : j < k)
    (u : r ≤ orderTime t o) (h : i ≤ orderCap t o*orderCap t o) (n : ℕ) :
    r*i*(heightN t j*n) ≤ heightN t k*n := by
  have e := Nat.mul_le_mul u h
  rw [orderTime,orderCap,← pow_mul,← pow_add,← pow_add] at e
  exact move_index big lo v e (le_trans
    (by omega : (o+o)*757662+((o+o)+(o+o)) ≤ 120000000^2)
    (Nat.pow_le_pow_left big 2)) n

end

/-! The difference property for returns on each tested progression. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def returns (J : E →L[ℝ] E) (X : Rot E) (i : ℕ) := 1/100 < bias J (X^i)
def strength (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :=
  |tau (P.starProjection*op (X^i))|

omit [DecidableEq (Rot E)] in
theorem strength_unit [Nontrivial E] (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :
    0 ≤ strength P X i ∧ strength P X i ≤ 1 :=
  ⟨abs_nonneg _,(tau_bound _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (norm_op _)))⟩

omit [FiniteDimensional ℝ E] in
theorem power_progression (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) (h : k ≤ orderCap t o*orderCap t o) :
    X^(r*k) ∈ normalRange D T q (heightN t (j+1)*n) :=
  range_le one (order_bound big valid lo (by omega) u h n) (range_pow one x _)

omit [FiniteDimensional ℝ E] in
theorem power_inside (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) :
    X^r ∈ normalRange D T q (heightN t (j+1)*n) := by
  have p : 0 < orderCap t o := pow_pos (by omega : 0 < t) _
  simpa only [mul_one] using power_progression big valid one x lo u
    (show 1 ≤ orderCap t o*orderCap t o from Nat.mul_pos p p)

theorem HighLaw.step [Nontrivial E] (h : HighLaw D T J t n q) (s : ScalarList J K)
    (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t l*n)) (lo : 3 ≤ l) (hi : l ≤ 140000)
    (u : r ≤ orderTime t o) :
    ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (r*i) → returns J X (r*j) → returns J X (r*(i-j)) := by
  intro i e j f a b
  have w (k : ℕ) (d : k ≤ orderCap t o*orderCap t o) (hit : returns J X (r*k)) :
      1-bias J (X^(r*k)) ≤ (1/100)^2 :=
    (h _ (range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l+1 ≤ 150000)))
      (power_progression big valid one x lo u d)) hit).trans (by norm_num)
  have v : 1-bias J ((X^(r*j))⁻¹) ≤ (1/100)^2 := by
    rw [bias_reverse s]
    exact w j (f.le.trans e) b
  have g := bias_step s (by norm_num) le_rfl (w i e a) v
  rw [show X^(r*i)*(X^(r*j))⁻¹ = X^(r*(i-j)) by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,← mul_add,Nat.sub_add_cancel f.le]] at g
  exact g

end

/-! A first alternative for the trace sum or a power of high stable quality. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open Sketch.Spectrum

def GoodPower (J : E →L[ℝ] E) (P : Submodule ℝ E) (X : Rot E) (t k o : ℕ) :=
  let f := quality (returns J X) (strength P X) (orderCap t o)
  0 < k ∧ k ≤ orderTime t o ∧ f 1 ≤ f k ∧ ((↑(t^27:ℕ):ℝ))^3 ≤ f k ∧
    ∀ j < orderCap t o, f (k*(j+1)) ≤ (↑(t^27:ℕ):ℝ)*f k

omit [FiniteDimensional ℝ E] in
theorem power_base (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500) (d : divisorBase ≤ t) :
    6000001 ≤ t^27 ∧ divisorBase ≤ t^27 ∧ 0 < orderCap t o ∧ orderCap t o ≤ (t^27)^757662 :=
  ⟨(le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)),
    d.trans (Nat.le_self_pow (by decide) _),pow_pos (by omega : 0 < t) _,
    (order_small big valid).trans (Nat.pow_le_pow_right (by positivity : 0 < t^27) (by decide))⟩

theorem power_choice [Nontrivial E] (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500)
    (base : divisorBase ≤ t) (clear : ¬ Resonance J (t^(o+o)) X)
    (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (1*i) → returns J X (1*j) → returns J X (1*(i-j))) (P : Submodule ℝ E) :
    (∑ j ∈ range (orderCap t o), strength P X (1*(j+1))^2 ≤ (t:ℝ)^8505) ∨
      ∃ k, GoodPower J P X t k o := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  by_cases g : ∃ j, 0 < j ∧ j ≤ orderCap t o ∧
      (↑(t^27:ℕ):ℝ)^3 ≤ quality (returns J X) (strength P X) (orderCap t o) j
  · exact Or.inr (loud_quality b p (order_small big valid) (strength_unit P X) g)
  push Not at g
  have l := quiet_powers (A:=returns J X) (W:=strength P X) b d p m le_rfl
    (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩) s (fun j a c => (g j a c).le)
  rw [Nat.cast_pow,← pow_mul] at l
  exact Or.inl l

end

/-! A power of high quality preserves the trace, with no return at one or two. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open Sketch.Spectrum

theorem GoodPower.strengths [Nontrivial E] (h : GoodPower J P X t k o)
    (big : 120000000 ≤ t) (clear : ¬ Resonance J (t^(o+o)) X) :
    strength P X 1 ≤ strength P X k ∧ invPower t o ≤ strength P X k ∧
      bias J (X^k) ≤ 1/100 ∧ bias J ((X^k)^2) ≤ 1/100 := by
  obtain ⟨_,_,u,v,_⟩ := h
  have m : 0 < (orderCap t o:ℝ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < t) _)
  have w : (3:ℝ) ≤ (↑(t^27:ℕ):ℝ)^3 := by
    exact_mod_cast (show 3 ≤ (t^27)^3 from
      le_trans (by omega : 3 ≤ t) ((Nat.le_self_pow (by decide) t).trans
        (Nat.le_self_pow (by decide) _)))
  have z : localOrder (returns J X) (orderCap t o) 1=orderCap t o :=
    initial_order (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩)
  unfold quality at u v
  rw [z] at u
  have r := (strength_unit P X k).1
  have l := (strength_unit P X k).2
  have d := w.trans v
  have a : 2 < localOrder (returns J X) (orderCap t o) k := by
    have f := d.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ r l))
    exact lt_of_lt_of_le (by decide : 2 < 3) (by exact_mod_cast f)
  have b := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (local_bound (returns J X) (orderCap t o) k)) (sq_nonneg (strength P X k))
  refine ⟨le_of_sq_le_sq (le_of_mul_le_mul_left (u.trans b) m) r,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ r
    apply le_of_mul_le_mul_left _ m
    unfold orderCap at m
    rw [sq (invPower t _),invPower_mul,invPower,power,orderCap,
      mul_inv_cancel₀ m.ne']
    exact le_trans (by norm_num : (1:ℝ) ≤ 3) (d.trans b)
  · have g := local_clear (by decide : 0 < 1) (lt_trans (by decide : 1 < 2) a)
    rw [mul_one] at g
    exact le_of_not_gt g
  rw [← pow_mul]
  exact le_of_not_gt (local_clear (by decide) a)

end

/-! Trace sums in the shorter window. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open Sketch.Spectrum

theorem GoodPower.sum (h : GoodPower J P X t k o) (big : 120000000 ≤ t) (valid : 3810000 ≤ o ∧ o ≤ 10138500)
    (base : divisorBase ≤ t) (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (k*i) → returns J X (k*j) → returns J X (k*(i-j)))
    (sm : strength P X k ≤ invPower t 3810000) :
    ∑ j ∈ range (t^7620000), strength P X (k*(j+1))^2 ≤ (t:ℝ)^8505 := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  obtain ⟨_,_,_,_,g⟩ := h
  have l : t^7620000 ≤ orderCap t o := Nat.pow_le_pow_right (by omega : 0 < t) (by omega)
  have u := stable_powers b d p m l s g
  have v : (↑(t^7620000:ℕ):ℝ)*(strength P X k)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) sm 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [sq,invPower_mul,invPower,power,show 3810000+3810000=7620000 by decide,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < t) _).ne')]
  rw [mul_left_comm,Nat.cast_pow t 27,← pow_mul] at u
  exact u.trans ((mul_le_of_le_one_right (by positivity) v).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1:ℝ) ≤ t) (by decide)))

end

/-! Passing from the shifted sum to spectral lightness for the new word. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem shifted_total [Nontrivial E] (big : 120000000 ≤ t)
    (a : ∑ j ∈ range l, strength P X (k*(j+1))^2 ≤ (t:ℝ)^8505) :
    ∑ i ∈ range l, tau (P.starProjection*op ((X^k)^i))^2 ≤ (t:ℝ)^8750 := by
  have b : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have c : (1:ℝ) ≤ t := le_trans (by norm_num) b
  have m : (t:ℝ)^8505+1 ≤ (t:ℝ)^8750 := by
    refine le_trans ?_ (pow_le_pow_right₀ c (by decide : 8505+1 ≤ 8750))
    rw [pow_succ _ 8505]
    linarith only [one_le_pow₀ c (n:=8505),mul_le_mul_of_nonneg_left b
      (by positivity : 0 ≤ (t:ℝ)^8505)]
  have y : ∑ i ∈ range (l+1), strength P X (k*i)^2 ≤ (t:ℝ)^8750 := by
    rw [sum_range_succ']
    exact (add_le_add a (pow_le_one₀ (abs_nonneg _) (strength_unit P X _).2)).trans m
  rw [sum_range_succ] at y
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans y)
  simp only [strength,sq_abs,pow_mul,le_refl]

theorem shifted_light [Nontrivial E] (big : 120000000 ≤ t) (s : ProbeSpace t)
    (g : (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E)
    (high : t^74349000 < finrank ℝ E) (m : j ≤ 74349000)
    (a : ∑ i ∈ range (t^j), strength P X (k*(i+1))^2 ≤ (t:ℝ)^8505) :
    LightAt (X^k) t j :=
  light_six s (pow_pos (by omega : 0 < t) _)
    ((Nat.pow_le_pow_right (by omega) m).trans high.le) le_rfl
    (light_complement s g) (shifted_total big a)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPowerEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The alternatives after power balancing on the chosen summand. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open Sketch.Spectrum

def PowerOptions (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q l k o : ℕ) : Prop :=
  ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), invPower t k ≤ |tau (P.starProjection*op Y)| ∧
    (LightAt Y t (o+o) ∨ (invPower t o ≤ |tau (P.starProjection*op Y)| ∧
      LightAt Y t 7620000) ∨ (invPower t 3810000 ≤ |tau (P.starProjection*op Y)| ∧
        bias J Y ≤ 1/100 ∧ bias J (Y^2) ≤ 1/100))

theorem Signal.balance [Nontrivial E] (w : Signal D T J P t n q l k o)
    (h : HighLaw D T J t n q) (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^74349000 < finrank ℝ E) (lo : 3 ≤ l) (hi : l ≤ 140000) (valid : 3810000 ≤ o ∧ o ≤ 10138500) :
    PowerOptions D T J P t n q l k o := by
  obtain ⟨X,x,r,a⟩ := w
  have p : 0 < orderTime t o := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c {r : ℕ} (le : r ≤ orderTime t o) := h.step s big valid one x lo hi le
  rcases power_choice big valid base r (c (r:=1) p) P with small|⟨i,b⟩
  · refine ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l ≤ l+1))) x,
      a,Or.inl ?_⟩
    have f := shifted_light big g v.trace high (by omega : (o+o) ≤ 74349000) small
    rwa [pow_one] at f
  obtain ⟨d,e,f,m⟩ := b.strengths big r
  rw [strength,pow_one] at d
  have ip : i ≤ orderTime t o := b.2.1
  refine ⟨X^i,power_inside big valid one x lo ip,a.trans d,Or.inr ?_⟩
  rcases le_total (strength P X i) (invPower t 3810000) with y|y
  · exact Or.inl ⟨e,shifted_light big g v.trace high (by decide) (b.sum big valid base (c ip) y)⟩
  exact Or.inr ⟨y,f,m⟩

end

/-! The trace and spread assertion needed in the remaining range. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def SpreadStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 180000 → ∀ X ∈ normalRange D T q (heightN t l*n), TwoTraces J X →
    ∀ k ≤ 3810000, invPower t k ≤ |tau (P.starProjection*op X)| →
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), LightAt Y t 13311000 ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op Y)|

theorem Signal.grow (h : Signal D T J P t n q l k o) (one : 1 ∈ D)
    (big : 120000000 ≤ t) (m : l ≤ j) : Signal D T J P t n q j k o := by
  obtain ⟨X,x,w,v⟩ := h
  exact ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big m)) x,w,v⟩

theorem Advance.output (h : Advance D T J P t n q j w)
    (r : 3 ≤ l) (h₁ : l ≤ 130000) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ 40000000)
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ 20983293) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m 7830000 := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

theorem trace_min {k j t : ℕ} {x : ℝ} (u : invPower t k ≤ x)
    (v : invPower t j ≤ x) : invPower t (min k j) ≤ x := by
  rcases le_total k j with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

end

/-! A deterministic bound for the next trace in every branch. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Improves (k m o w : ℕ) : Prop :=
  (m = 0 ∨ 4 ≤ m) ∧ m ≤ 20983293 ∧ k ≤ 40000000 ∧
  k+k+1001 ≤ w+m ∧ 2*min k o+1001 ≤ 9958700+m ∧
  (min k 3810000+min k 3810000+1000)+(min k 3810000+min k 3810000+1000)+1001 ≤ 17757500+m

theorem PowerOptions.next (u : PowerOptions D T J P t n q l k o)
    (adv : Advance D T J P t n q (o+o) w)
    (peak : Advance D T J P t n q 13311000 17757500)
    (mid : Advance D T J P t n q 7620000 9958700) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ 120000) (r : Improves k m o w) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m 7830000 := by
  obtain ⟨X,x,b,c⟩ := u
  obtain ⟨g,h,e,d,f,y⟩ := r
  rcases c with c|⟨v,c⟩|⟨v,b₁,b₂⟩
  · obtain ⟨k₁,k₂⟩ := adv.output (by omega) (by omega) x c e b g h d
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  · have q₁ : min k o ≤ 40000000 := by omega
    obtain ⟨k₁,k₂⟩ := mid.output (by omega) (by omega) x c q₁ (trace_min b v) g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  have s : TwoTraces J X := by
    refine ⟨b₁.trans (by norm_num),?_⟩
    rw [bias,map_pow] at b₂
    exact b₂.trans (by norm_num)
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k 3810000)
    (by omega) (trace_min b v)
  have q₂ : min k 3810000+min k 3810000+1000 ≤ 40000000 := by clear * - k; omega
  have q₃ : (min k 3810000+min k 3810000+1000)+(min k 3810000+min k 3810000+1000)+1001
      ≤ 17757500+m := y
  exact peak.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end

/-! Termination of the iteration, given the high-bias rule and the spreading estimate. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Selection.forbid [Nontrivial E] (a : Selection D T J P t n q)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^74349000 < finrank ℝ E) : False := by
  have first := (a.1.balance h s v big g base one high (by decide) (by decide)
    (by decide)).next a.2.1 a.2.2.2.1 a.2.2.2.2 p one big (by decide) (by decide)
      (by unfold Improves; decide : Improves 23733406 20968800 10138500 26499600)
  have step {l k m : ℕ} (x : Signal D T J P t n q l k 7830000)
      (r : 3 ≤ l) (u : l ≤ 120000) (d : Improves k m 7830000 20976600) :=
    (x.balance h s v big g base one high r (by omega) (by decide)).next
      a.2.2.1 a.2.2.2.1 a.2.2.2.2 p one big r u d
  have y1 := step first.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20968800 20962600 7830000 20976600)
  have y2 := step y1.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20962600 20950200 7830000 20976600)
  have y3 := step y2.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20950200 20925400 7830000 20976600)
  have y4 := step y3.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20925400 20875800 7830000 20976600)
  have y5 := step y4.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20875800 20776600 7830000 20976600)
  have y6 := step y5.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20776600 20578200 7830000 20976600)
  have y7 := step y6.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20578200 20181400 7830000 20976600)
  have y8 := step y7.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 20181400 19387800 7830000 20976600)
  have y9 := step y8.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 19387800 17800600 7830000 20976600)
  have y10 := step y9.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 17800600 14626200 7830000 20976600)
  have y11 := step y10.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 14626200 8277400 7830000 20976600)
  have y12 := step y11.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 8277400 5702900 7830000 20976600)
  have y13 := step y12.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 5702900 1448700 7830000 20976600)
  have y14 := step y13.2 (by decide) (by decide)
    (by unfold Improves; decide : Improves 1448700 0 7830000 20976600)
  exact (by decide : ¬4 ≤ 0) y14.1

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthDescentEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A fixed number of steps suffices to take the bias below one per cent. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem deficit_limit : 1 < (201/200:ℝ)^20000*(1/10^28) := by
  have a : (2:ℝ) ≤ (201/200:ℝ)^200 := by norm_num
  have k := pow_le_pow_left₀ (by norm_num) a 100
  rw [← pow_mul] at k
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2^100*(1/10^28))
    (mul_le_mul_of_nonneg_right k (by norm_num))

theorem deficit_step (lo : 1/100 < a) (hi : 1/10^28 ≤ 1-a) (step : b ≤ a^2+1/10^40) :
    (201/200)*(1-a) ≤ 1-b := by
  have p := mul_nonneg (sub_nonneg.mpr lo.le) (le_trans (by norm_num) hi)
  linarith only [p,hi,step]

theorem deficit_base (i : ℕ) : (1:ℝ)/10^28 ≤ (201/200)^i*(1/10^28) :=
  le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

end

/-! Iterating the short commutator step until the trace is small. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def SquareStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ l, 150000 ≤ l → l ≤ 170000 → ∀ X ∈ normalRange D T q (heightN t l*n),
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), SquaresBias 2 (1/10^40) J X Y

theorem SquareStep.descend (s : SquareStep D T J t n q)
    (x : X ∈ normalRange D T q (heightN t 150000*n)) (a : 1/100 < bias J X)
    (d : 1/10^28 ≤ 1-bias J X) :
    ∃ i ≤ 20000, ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
      1/20000 ≤ bias J Y ∧ bias J Y ≤ 1/100 := by
  by_contra! bad
  have induct (i : ℕ) (h : i ≤ 20000) :
      ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
        1/100 < bias J Y ∧ (201/200)^i*(1/10^28) ≤ 1-bias J Y := by
    induction i with
    | zero => exact ⟨X,x,a,by rw [pow_zero,one_mul]; exact d⟩
    | succ i ih =>
      obtain ⟨Y,y,b,c⟩ := ih (by omega)
      obtain ⟨Z,z,v⟩ := s _ (by omega) (by omega) Y y
      have g : 1/20000 ≤ bias J Z := by
        linarith only [v.lower,pow_le_pow_left₀ (by norm_num) b.le 2]
      refine ⟨Z,z,bad (i+1) h _ z g,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 201/200)).trans
        (deficit_step b ((deficit_base _).trans c) v.upper)
  obtain ⟨Y,_,_,b⟩ := induct 20000 le_rfl
  exact deficit_limit.not_ge (b.trans (sub_le_self _ (norm_nonneg _)))

end

/-! Projected trace after one more squaring. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Shield.strong [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (a : 1/20000 ≤ bias J X)
    (g : SquaresBias 2 (1/10^40) J X Y) :
    invPower t 2 ≤ |tau (P.starProjection*op Y)| := by
  have b : 6000001 ≤ t := by omega
  have u : invPower t 2 ≤ 1/10^15 := by
    have y : (120000000:ℝ) ≤ t := by exact_mod_cast big
    rw [invPower,power,Nat.cast_pow]
    exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) y 2)).trans (by norm_num)
  have e := corner_error v.rk (by omega) (op Y)
  rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,tau_comm (op Y)] at e
  have h : |tau (op Y)-tau (P.starProjection*op Y)| ≤ invPower t 2 := by
    refine (e.trans (mul_le_of_le_one_right (by positivity) (norm_op Y))).trans ?_
    rw [← Nat.cast_pow]
    exact invPower_mono b (by decide : 2 ≤ 70000)
  linarith only [u,g.real,(abs_le.mp h).2,pow_le_pow_left₀ (by norm_num) a 2,
    le_abs_self (tau (P.starProjection*op Y))]

theorem SquareStep.high [Nontrivial E] (s : SquareStep D T J t n q)
    (a : TwoGains D T P t n q H) (v : Shield D t n q Q P)
    (p : SpreadStep D T J P t n q) (o : 1 ∈ D) (big : 120000000 ≤ t) :
    HighLaw D T J t n q := by
  intro X x k
  by_contra! bad
  obtain ⟨i,u,Y,y,b,c⟩ := s.descend x k bad.le
  obtain ⟨Z,z,f⟩ := s _ (by omega) (by omega) Y y
  obtain ⟨V,h,g,l⟩ := p _ (by omega) (by omega) Z z (f.second c) 2 (by decide) (v.strong big b f)
  have r := range_le o (Nat.mul_le_mul_right n
    (height_le big (by omega : 150000+i+1+1 ≤ 200000))) h
  exact (a.1.excludes r g (by decide : 2+2+1000 ≤ 40000000) (by decide)).not_ge l

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSquareEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! An integral base adapted to the dimension of the surviving block. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Adjusted (t d u : ℕ) : Prop where
  big : 120000000 ≤ t
  low : t^28 ≤ u
  high : u^4 ≤ t^128
  floor : u^2011799*t^13326999 ≤ d
  top : d ≤ u^2011799*t^13327000

theorem fit_floor (g : ProbeSpace t) (big : 120000000 ≤ t) (p : 0 < x)
    (a : x^2011799*t^13327000 < d) :
    (x+1)^2011799*t^13326999 ≤ d := by
  have l : 2^2011799 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_trans (by decide : 2011799 ≤ 10^160) g.1)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine le_trans ?_ a.le
  have w := Nat.pow_le_pow_left (show x+1 ≤ x*2 by omega) 2011799
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [mul_pow,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  exact (Nat.mul_le_mul_right _ l).trans_eq (pow_succ' t 13326999).symm

theorem fit_ceiling (big : 120000000 ≤ t) (f : u^2011799*t^13326999 ≤ d)
    (hi : d ≤ t^74650000) : u^4 ≤ t^128 := by
  have tp : 0 < t := by omega
  have e : u^2011799 ≤ t^61323001 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos tp 13326999)
    rw [← pow_add]
    exact f.trans hi
  apply le_of_pow_le_pow_left₀ (by decide : (502949:ℕ) ≠ 0) (by omega)
  rw [← pow_mul,← pow_mul]
  by_cases a : 0 < u
  · exact (Nat.pow_le_pow_right a (by decide : 4*502949 ≤ 2011799)).trans
      (e.trans (Nat.pow_le_pow_right tp (by decide)))
  rw [show u=0 by omega,zero_pow (by decide : 4*502949 ≠ 0)]
  exact Nat.zero_le _

theorem adjust (g : ProbeSpace t) (big : 120000000 ≤ t) (lo : t^74349000 < d)
    (hi : d ≤ t^74650000) : ∃ u, Adjusted t d u := by
  have tp : 0 < t := by omega
  have m : ∃ x : ℕ, d ≤ x^2011799*t^13327000 := by
    exact ⟨d,(Nat.le_self_pow (by decide) d).trans
      (Nat.le_mul_of_pos_right _ (pow_pos tp _))⟩
  let u := Nat.find m
  have a : d ≤ u^2011799*t^13327000 := Nat.find_spec m
  have b : t^28 < u := by
    by_contra! e
    apply lo.not_ge
    refine (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _))).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  have c : 0 < u-1 := by have := Nat.le_self_pow (by decide : 28 ≠ 0) t; omega
  have f : (u-1)^2011799*t^13327000 < d :=
    lt_of_not_ge (Nat.find_min m (show u-1 < u by omega))
  have r := fit_floor g big c f
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at r
  exact ⟨u,big,b.le,fit_ceiling big r hi,r,a⟩

end

/-! The adjusted base gives room for the existing moment estimates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.huge (a : Adjusted t d u) : 6000001 ≤ u :=
  le_trans (by have := a.big; omega : 6000001 ≤ t) ((Nat.le_self_pow (by decide) _).trans a.low)

theorem Adjusted.up (a : Adjusted t d u) (h : 128*i ≤ 4*j) : u^i ≤ t^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_comm i,pow_mul,← pow_mul t j 4]
  refine (Nat.pow_le_pow_left a.high _).trans ?_
  rw [← pow_mul,mul_comm j]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.down (a : Adjusted t d u) (h : i ≤ 28*j) : t^i ≤ u^j := by
  refine le_trans ?_ (Nat.pow_le_pow_left a.low _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.dim (a : Adjusted t d u) : d ≤ u^3000001 := by
  refine a.top.trans ((Nat.mul_le_mul_left _
    (a.down (by decide : 13327000 ≤ 28*988202))).trans ?_)
  rw [← pow_add]

theorem Adjusted.floor_log (a : Adjusted t d u) : 2300000 ≤ Nat.log u d := by
  apply Nat.le_log_of_pow_le (by have := a.huge; omega)
  refine le_trans ?_ a.floor
  rw [show 2300000=2011799+288201 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.up (by decide))

theorem Adjusted.dim_pos (a : Adjusted t d u) : 0 < d := by
  have h : 0 < t := by have := a.big;omega
  have b : 0 < u := by have := a.huge;omega
  exact lt_of_lt_of_le (by positivity) a.floor

theorem Adjusted.top_log (a : Adjusted t d u) : Nat.log u d ≤ 2500000 := by
  apply le_of_not_gt
  intro k
  have h := Nat.pow_lt_pow_right (by have := a.huge;omega : 1 < u) k
  refine h.not_ge ((Nat.pow_log_le_self u a.dim_pos.ne').trans (a.top.trans ?_))
  rw [show 2500000=2011799+488201 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.down (by decide))

end

/-! Two-sided estimates for the order of the design in the adjusted base. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.order_low (a : Adjusted t d u) : t^13326000 ≤ Pace.Sketch.momentOrder u d := by
  have y := a.huge
  have p := a.floor_log
  have q := a.top_log
  have k : Nat.log u d+1 ≤ 2011799+(Pace.Sketch.powerLength u d+20)+2 := by
    unfold Pace.Sketch.powerLength
    omega
  have b := a.floor.trans ((Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le.trans
    (Nat.pow_le_pow_right (by omega) k))
  rw [pow_add u (2011799+(Pace.Sketch.powerLength u d+20)) 2,pow_add u 2011799 (Pace.Sketch.powerLength u d+20),mul_assoc] at b
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2)
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left b (pow_pos (by omega) _))
  refine (Nat.mul_le_mul_left _ (a.up (by decide : 128*2 ≤ 4*999))).trans ?_
  rw [← pow_add]

theorem Adjusted.order_high (a : Adjusted t d u) : Pace.Sketch.momentOrder u d ≤ t^13327000 := by
  have y := a.huge
  have p := a.floor_log
  have k : 2011799+(Pace.Sketch.powerLength u d+20) ≤ Nat.log u d := by unfold Pace.Sketch.powerLength; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < u) 2011799)
  rw [Pace.Sketch.momentOrder,← pow_add]
  exact (Nat.pow_le_pow_right (by omega) k).trans ((Nat.pow_log_le_self _ a.dim_pos.ne').trans a.top)

theorem Adjusted.fee (a : Adjusted t d u) : (tower t 26779110)⁻¹ ≤ (tower u 518560)⁻¹ := by
  apply inv_anti₀ (tower_pos _ _)
  rw [← height_cast,← height_cast]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (a.up (by decide)))

end

/-! The exceptional field space is small enough for short unprojected rows. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.rank (a : Adjusted t d u) (high : t^74349000 < d) (m : r ≤ t^74275000) :
    r ≤ u^(Nat.log u d-2000) := by
  have y := a.huge
  have k := a.floor_log
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2001)
  rw [← pow_add,show Nat.log u d-2000+2001=Nat.log u d+1 by omega]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le
  refine (Nat.mul_le_mul m (a.up (by decide : 128*2001 ≤ 4*74000))).trans ?_
  rw [← pow_add]
  exact high.le

theorem Adjusted.small (a : Adjusted t d u) : 10*u^1+17 ≤ Pace.Sketch.momentOrder u d := by
  have y := a.huge
  refine le_trans ?_ ((a.up (by decide : 128*2 ≤ 4*13326000)).trans a.order_low)
  rw [pow_one]
  nlinarith only [y]

theorem Adjusted.tight (a : Adjusted t d u) : 2*(power u 2)⁻¹ ≤ 1/10^40 := by
  have b : 120000000 ≤ t := a.big
  have e : 2*10^40 ≤ u^2 := le_trans (by decide : 2*10^40 ≤ 120000000^52)
    ((Nat.pow_le_pow_left b _).trans (a.down (by decide)))
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos a.huge _) (by norm_num : (0:ℝ) < 10^40),
    one_mul,power]
  exact_mod_cast e

end

/-! The original law with the adjusted moment order. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.adjusted (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) : Pace.Sketch.MomentLaw law u Q J K := by
  intro V v I _ r x y z w
  exact (m.test V ⟨v.left,v.right,v.fix⟩ (r.trans (a.order_high.trans
    (Nat.pow_le_pow_right (by have := a.big; omega) (by decide)))) x y z w).trans a.fee

theorem FieldDesign.diffs (m : FieldDesign t p D T J K Q law η)
    (one : 1 ∈ D) (sym : D⁻¹=D) {x : Mark E} (h : x ∈ (symLaw law).atoms) :
    x.2 ∈ D^(2*reachField η (tower t 26789110)) := by
  obtain ⟨k,u,l⟩ := m.short
  obtain ⟨b,c⟩ := mem_marks.mp (sym_short sym u h)
  exact pow_subset_pow_right one (b.trans (Nat.mul_le_mul_left 2 l)) c

theorem FieldDesign.short_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) (high : t^74349000 < finrank ℝ E)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1) :
    (symLaw law).mean (scaledErrors u 1 2 (units4 J K) M N) ≤ 1/2 := by
  have v := a.floor_log
  have i : power u (Nat.log u (finrank ℝ E)) ≤ dR E :=
    Nat.cast_le.mpr (Nat.pow_log_le_self u a.dim_pos.ne')
  have r : dR Q ≤ power u (Nat.log u (finrank ℝ E)-2000) :=
    Nat.cast_le.mpr (a.rank high m.rank)
  have f := rank_allowance (s:=Nat.log u (finrank ℝ E)-3000) a.huge i r (dR_nonneg Q)
    (by omega)
  exact Pace.Sketch.relaxed_errors a.huge a.dim (m.adjusted a).sym (Pace.Sketch.reversible_sym _) s x z a.small i f
    (by omega)

end

/-! The two short loop equations for one relative draw. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped commutatorElement

theorem read_short {A B : MomentGrid} (h : Meets (u^1) (2*(power u 2)⁻¹) A B)
    (a : Adjusted t n u) : Meets 2 (1/10^40) A B := by
  have k : 2 ≤ u^1 := by rw [pow_one]; have := a.huge; omega
  intro m ml
  exact (sum_le_sum_of_subset_of_nonneg (range_mono k) (fun _ _ _ => norm_nonneg _)).trans
    ((h m (ml.trans k)).trans (mul_le_mul_of_nonneg_right a.tight (by positivity)))

theorem square_rows [Nontrivial E] (s : ScalarList J K) (a : Adjusted t n u)
    (x : Commute J (op X)) (v : Commute J (op Y))
    (p : scaledErrors u 1 2 (units4 J K) (op X) (adjoint (op X)) Y ≤ 1) :
    SquaresBias 2 (1/10^40) J X ⁅X,Y⁆ := by
  obtain ⟨l,r⟩ := read_errors a.huge p
  have j := (field_skew s).1
  have z := commute_adj x j
  exact commutator_step s v le_rfl (by norm_num)
    (read_short (l.meets s x (commute_spun v j z)) a)
    (read_short (reversed_equations s x z v r) a)

end

/-! Cost of a commutator with a relative draw from the short law. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped commutatorElement

omit [FiniteDimensional ℝ E] in
theorem range_comm (big : 120000000 ≤ t) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (r : 0 < n) (h : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n)) (y : Y ∈ D^(2*q)) :
    ⁅X,Y⁆ ∈ normalRange D T q (heightN t (l+1)*n) := by
  have m := range_mul o x (range_act o sym (range_inv sym x) y)
  rw [commutatorElement_def,mul_assoc X Y,mul_assoc X (Y*X⁻¹)]
  refine range_le o ?_ m
  have w := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 6 ≤ 80000))
  rw [mul_assoc] at w
  have p := Nat.mul_pos (height_pos t l) r
  omega

end

/-! The squaring assertion follows from the existing field design. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.square (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) :
    SquareStep (relatives s B) T J t n (reachField η (tower t 26789110)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  intro l h _ X x
  have b := m.short_rows a z.high z.units (norm_op X)
    (show ‖adjoint (op X)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
  obtain ⟨w,r,c,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg a.huge _ _)
    (fun _ => scaledErrors_nonneg a.huge _ _) b b
  have y := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn (by omega) x y,
    square_rows z.units a (word_central z.left (in_range.mp x).1) (word_central z.left y) c⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthExactBand -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The nonnegative harmonic mass on the truncated radial grid. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

structure WaveGrid (N m h k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ m
  low : 0 ≤ ρ
  high : ρ ≤ 1
  mid : 1/2 ≤ ρ^k
  quiet : Disc.Quiet N m h ρ (45*N)

def radial (N : ℕ) (ρ : ℝ) (i : ℕ) : ℂ := ρ*phase N i

def wave (N m : ℕ) (ρ : ℝ) (Y : Rot E) (i : ℕ) : ℝ :=
  1+(signal m Y (radial N ρ i)).re

theorem WaveGrid.size (s : WaveGrid N m h k ρ) : 0 < N := by
  have := s.quiet.extra
  omega

theorem WaveGrid.unit (s : WaveGrid N m h k ρ) (i : ℕ) : ‖radial N ρ i‖ = ρ := by
  rw [radial,norm_mul,phase_norm s.size,mul_one,Complex.norm_real,Real.norm_of_nonneg s.low]

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.total (s : WaveGrid N m h k ρ) (Y : Rot E) :
    ∑ i ∈ range N, wave N m ρ Y i = N := by
  have r := s.quiet.extra
  have l := congrArg Complex.re (return_cancel (h := 0) Y ρ (by simpa using
    (show m < N by omega) : (0+1)*m < N))
  simp only [pow_zero,mul_one,Complex.re_sum,Complex.zero_re] at l
  simp only [wave,radial,sum_add_distrib,l,sum_const,card_range,nsmul_eq_mul,mul_one,add_zero]

theorem signal_short (Y : Rot E) (m : ℕ) (a : ‖z‖ ≤ 1) : ‖signal m Y z‖ ≤ m := by
  have f := signal_trim Y (Nat.zero_le m) a
  simpa [signal_form] using f

theorem wave_bounds [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ) :
    0 ≤ wave N m ρ Y i ∧ wave N m ρ Y i ≤ 2*m := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  have b : ‖signal m Y z‖ ≤ m := signal_short _ _ a
  have n : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have p : (1:ℝ) ≤ m := by exact_mod_cast s.quiet.pos
  have l := real_half (b.trans (by linarith only [p,n] : (m:ℝ) ≤ 45*N))
    (mul_nonneg (by positivity) (pow_nonneg s.low _)) s.quiet.tiny
    (jump_unit Y s.quiet.pos u) e
  change 0 ≤ 1+(signal m Y z).re ∧ 1+(signal m Y z).re ≤ 2*m
  exact ⟨by linarith only [l], by linarith only [p,(Complex.re_le_norm _).trans b]⟩

end

/-! On costly directions, subtract the oscillatory term before summing. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

theorem wave_step (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1/4) (h : ℕ)
    (v₀ : 0 ≤ 1+z.re) (p : 0 ≤ c) (good : c ≤ 1 → ‖z‖ ≤ 1/36) :
    (if 2 < 1+z.re then 1+z.re else 0) ≤ (z*w^h).re+(2*h+2)*c+(1/2)^h := by
  rcases le_total c 1 with l|l
  · have a := good l
    have o : ¬ 2 < 1+z.re := by linarith only [(Complex.re_le_norm _).trans a]
    simp only [o,↓reduceIte]
    have m : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (jump_small a b e) _)
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans m)).1,
      show 0 ≤ (2*(h:ℝ)+2)*c by positivity]
  have y := (Complex.re_le_norm _).trans (jump_diff b (e.trans (by norm_num)) h)
  rw [Complex.sub_re] at y
  have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
  split
  · linarith only [y,v,show (0:ℝ) ≤ (1/2)^h by positivity]
  · linarith only [y,v,v₀,show (0:ℝ) ≤ (1/2)^h by positivity]

theorem wave_cost [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ)
    (p : 0 ≤ c) (g : c ≤ 1 → ‖signal N Y (radial N ρ i)‖ ≤ 1/40) :
    (if 2 < wave N m ρ Y i then wave N m ρ Y i else 0) ≤
      (signal m Y (radial N ρ i)*(jump m Y (radial N ρ i))^h).re+(2*h+2)*c+(1/2)^h := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  apply wave_step (jump_unit Y s.quiet.pos u) (e.trans s.quiet.acc) h (wave_bounds s Y i).1 p
  intro l
  have x := signal_trim Y (show m ≤ N by omega) a
  rw [show ‖z‖ = ρ from s.unit i] at x
  have y := norm_sub_norm_le (signal m Y z) (signal N Y z)
  rw [norm_sub_rev] at y
  have b : ‖signal N Y z‖ ≤ 1/40 := g l
  linarith only [x,y,s.quiet.trim,b]

end

/-! Linear mass bound on the directions of high density. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

def peaks (N m : ℕ) (ρ : ℝ) (Y : Rot E) :=
  (range N).filter (fun i => 2 < wave N m ρ Y i)

theorem WaveGrid.fees [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i ≤ (2*h+2)*c+N*(1/2)^h := by
  have a (i : ℕ) (hi : i ∈ range N) := wave_cost s Y i (g i hi).1 (g i hi).2
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel Y ρ s.quiet.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  simp only [radial] at y
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,j,zero_add] at y
  rw [peaks,sum_filter]
  exact y.trans (add_le_add_left (mul_le_mul_of_nonneg_left fee (by positivity)) _)

end

/-! Plancherel lower bound including the constant coefficient. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.energy (s : WaveGrid N m h k ρ) (Y : Rot E) :
    2*∑ i ∈ range N, wave N m ρ Y i ^ 2 =
      2*N+(N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2 := by
  have r := s.quiet.extra
  have a := real_sum Y ρ r
  rw [trim_energy Y (by omega : m ≤ N)] at a
  have b := s.total Y
  simp only [wave,radial,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have u (x : ℝ) : (1+x)^2 = 1+2*x+x^2 := by ring
  simp only [wave,radial,u,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [a,b]

theorem WaveGrid.large (s : WaveGrid N m h k ρ) (Y : Rot E)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (Y^i))^2) :
    (N:ℝ)*k ≤ 64*∑ i ∈ range N, wave N m ρ Y i ^ 2 := by
  have a (i : ℕ) (hi : i ∈ range k) :
      (1/2:ℝ)^2 * coeff Y i ^ 2 ≤ (ρ^(i+1)*coeff Y i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (s.mid.trans (pow_le_pow_of_le_one s.low s.high (mem_range.mp hi))) 2) (sq_nonneg _)
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono s.le) (fun _ _ _ => sq_nonneg _))
  rw [← mul_sum] at b
  have t : |tau (op (Y^0))| ≤ 1 := (tau_bound _).trans (norm_op _)
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,one_pow] at u
  have f := big.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ k)) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 8))
  rw [sum_range_succ'] at f
  change (k:ℝ) ≤ 8*((∑ i ∈ range k, coeff Y i ^ 2)+tau (op (Y^0))^2) at f
  have v : (k:ℝ) ≤ 32*(2+∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2) := by
    linarith only [f,b,u]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) N),s.energy Y]

end

/-! A band with concentrated powers must put mass at the peaks of the ambient wave. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem wave_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (s : WaveGrid N m h k ρ) (Y : Rot E) (V : Rot F)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (V^i))^2)
    (good : ∀ i ∈ range N, wave N m ρ Y i ≤ 2 → 128*wave N m ρ V i ≤ k) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ V i := by
  have a (i : ℕ) (hi : i ∈ range N) :
      128*wave N m ρ V i ^ 2 ≤ k*wave N m ρ V i+
        256*m*(if 2 < wave N m ρ Y i then wave N m ρ V i else 0) := by
    obtain ⟨p,q⟩ := wave_bounds s V i
    split
    · linarith only [mul_le_mul_of_nonneg_right q p,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p]
    · rename_i u
      linarith only [mul_le_mul_of_nonneg_right (good i hi (le_of_not_gt u)) p]
  have l := sum_le_sum a
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s.total V] at l
  rw [peaks,sum_filter]
  linarith only [l,s.large V big]

end

/-! Exact restriction to one invariant angle band. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_zero {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) (v : P) :
    (Y^i) v = (↑((V^i) v) : E) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have a := x v
    rw [zero_mul] at a
    replace a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
    rw [pow_succ,pow_succ]
    change (Y^i) (Y (P.subtypeₗᵢ v)) = _
    rw [a]
    exact ih (V v)

theorem shadow_realTr {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) :
    realTr (P.starProjection*op (Y^i)) = realTr (op (V^i)) := by
  let L := P.orthogonalProjectionOnto.comp (op (Y^i))
  have w : L.comp P.subtypeL = op (V^i) := by
    ext v
    change (P.orthogonalProjectionOnto ((Y^i) v) : E) = (↑((V^i) v) : E)
    rw [shadow_zero x i]
    exact starProjection_eq_self_iff.mpr ((V^i) v).prop
  exact (realTr_rect P.subtypeL L).trans (congrArg realTr w)

theorem band_exact (p : 0 < dR E) (Y : Rot E) (b : Set ℝ) :
    ∃ V : Rot (bandSpace Y b), Shadows (bandSpace Y b).subtypeₗᵢ Y V 0 := by
  have a := band_comm p (X := Y) (Y := Y) (δ := 0) (by simp [commError]) b
  rw [mul_zero] at a
  simpa only [mul_zero] using band_correct a (by norm_num)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthPeakLight -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Band dimension and the normalized trace of the exact restriction. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

theorem size_band (Y : Rot E) (b : Set ℝ) :
    dR (bandSpace Y b) = ((bandSet (angleBand Y) b).card : ℝ) := by
  rw [dR,bandSpace,axis_rank]

theorem alive_band (v : b ∈ bandIds (angleBand Y)) : Nontrivial (bandSpace Y b) := by
  have s : 0 < (bandSet (angleBand Y) b).card := by
    obtain ⟨i,_,e⟩ := mem_image.mp v
    exact card_pos.mpr ⟨i,(band_point _ _ _).mpr e⟩
  have v : 0 < finrank ℝ (bandSpace Y b) := by rw [bandSpace,axis_rank]; exact s
  exact finrank_pos_iff.mp v

variable [Nontrivial E]

def bandSpin (Y : Rot E) (b : Set ℝ) : Rot (bandSpace Y b) :=
  Classical.choose (band_exact dR_pos Y b)

theorem band_moment (v : b ∈ bandIds (angleBand Y)) (n : ℕ) :
    realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      dR (bandSpace Y b) * tau (op ((bandSpin Y b)^n)) := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  rw [bandSpin,shadow_realTr (Classical.choose_spec (band_exact dR_pos Y b)),tau_eq,
    ← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! The diagonal entries of a band projection distinguish the band exactly. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

theorem band_entry (Y : Rot E) (b : Set ℝ) (i : Fin (finrank ℝ E)) :
    cosWeight (angleBasis Y) (bandSpace Y b) i = if angleBand Y i = b then 1 else 0 := by
  unfold cosWeight bandSpace
  split
  · rename_i e
    subst b
    rw [starProjection_eq_self_iff.mpr (band_axis (angleBasis Y) (angleBand Y) i),
      real_inner_self_eq_norm_sq,(angleBasis Y).orthonormal.norm_eq_one,one_pow]
  · rename_i e
    rw [(starProjection_apply_eq_zero_iff _).mpr
      (band_orthogonal (angleBasis Y) (angleBand Y) e (band_axis _ _ i)),inner_zero_left]

theorem band_self_mass (Y : Rot E) (b : Set ℝ) :
    bandMass (angleBand Y) (cosWeight (angleBasis Y) (bandSpace Y b)) b =
      dR (bandSpace Y b) := by
  rw [size_band,bandMass]
  calc
    _ = ∑ _ ∈ bandSet (angleBand Y) b, (1:ℝ) := sum_congr rfl fun i hi => by
      rw [band_entry]
      simp only [(band_point _ _ _).mp hi,↓reduceIte]
    _ = _ := by simp

theorem band_trace_total (Y : Rot E) (n : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      realTr (op (Y^n)) := by
  have a := cos_weight_power (angle_diag Y) (⊤ : Submodule ℝ E) n
  rw [starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,one_mul] at a
  simp_rw [cos_weight_power (angle_diag Y),band_entry]
  rw [sum_comm,a]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  simp [band_mem,cosWeight,starProjection_top,(angleBasis Y).orthonormal.norm_eq_one]

end

/-! The rotation on each band has a large Fourier second moment. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

variable [Nontrivial E]

theorem band_large (v : b ∈ bandIds (angleBand Y)) (p : 0 < k) (l : k ≤ finrank ℝ E) :
    (k:ℝ) ≤ 8*∑ n ∈ range k, tau (op ((bandSpin Y b)^n)) ^ 2 := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  have a : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u := band_square_trace (angle_diag Y) (bandSpace Y b) p (angle_band_near a l)
  have f := single_le_sum (f := fun c => bandMass (angleBand Y)
    (cosWeight (angleBasis Y) (bandSpace Y b)) c ^ 2) (fun _ _ => sq_nonneg _) v
  rw [band_self_mass] at f
  have z := (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k)).trans u
  simp_rw [band_moment v,mul_pow] at z
  rw [← mul_sum] at z
  apply le_of_mul_le_mul_left _ (pow_pos (dR_pos (E := bandSpace Y b)) 2)
  linarith only [z]

end

/-! The ambient wave is the dimension-weighted average of its band waves. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

omit [FiniteDimensional ℝ E] in
theorem wave_sum (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    wave N m ρ Y i = 1+∑ n ∈ range m, tau (op (Y^(n+1)))*(radial N ρ i ^ (n+1)).re := by
  simp [wave,signal_form,Complex.re_sum,coeff]

variable [Nontrivial E]

theorem band_average (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i =
      dR E*wave N m ρ Y i := by
  have f : ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b) = dR E := by
    simp only [size_band,band_card_sum,Fintype.card_fin]
    rfl
  simp_rw [wave_sum,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,f,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  congr 1
  calc
    _ = ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^(n+1))) :=
      sum_congr rfl (fun _ v => (band_moment v _).symm)
    _ = _ := by rw [band_trace_total,tau_eq,← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! Estimate each heavy band by its mass in the peaks. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

variable [Nontrivial E]

theorem band_nonnegative (s : WaveGrid N m h k ρ) (i : ℕ)
    (v : b ∈ bandIds (angleBand Y)) :
    0 ≤ dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  exact mul_nonneg dR_pos.le (wave_bounds s _ i).1

theorem band_focus (s : WaveGrid N m h k ρ) (l : k ≤ finrank ℝ E)
    (v : b ∈ bandIds (angleBand Y)) (p : 256*dR E ≤ k*dR (bandSpace Y b)) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  apply wave_focus s _ _ (band_large v s.pos l)
  intro i _ good
  have u := (single_le_sum (fun _ w => band_nonnegative s i w) v).trans_eq
    (band_average Y N m ρ i)
  apply le_of_mul_le_mul_left _ (dR_pos (E := bandSpace Y b))
  linarith only [u,mul_le_mul_of_nonneg_left good (dR_pos (E := E)).le,p]

end

/-! Sum the heavy band estimate without losing a factor for the number of bands. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

variable [Nontrivial E] {r : ℕ}

theorem peak_mass (s : WaveGrid N m h k ρ) (Y : Rot E) (l : k ≤ finrank ℝ E)
    (p : 256*dR E ≤ (k:ℝ)*r) :
    (N:ℝ)*k*(bandLoss (angleBand Y) r).card ≤
      256*m*(dR E * ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i) := by
  have a (b : Set ℝ) (v : b ∈ bandIds (angleBand Y)) :
      (N:ℝ)*k*(if r < (bandSet (angleBand Y) b).card then
        ((bandSet (angleBand Y) b).card:ℝ) else 0) ≤
        256*m*∑ i ∈ peaks N m ρ Y, dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
    split
    · rename_i u
      have g : (r:ℝ) ≤ dR (bandSpace Y b) := by rw [size_band];exact_mod_cast u.le
      have o := band_focus s l v (p.trans (mul_le_mul_of_nonneg_left g (by positivity)))
      rw [← mul_sum,← size_band]
      have : Nontrivial (bandSpace Y b) := alive_band v
      linarith only [mul_le_mul_of_nonneg_right o (dR_pos (E := bandSpace Y b)).le]
    rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => band_nonnegative s i v)
  have u := sum_le_sum a
  rw [← mul_sum,← band_loss_sum,← mul_sum,sum_comm (s := bandIds (angleBand Y))] at u
  simp_rw [band_average] at u
  rwa [← mul_sum] at u

end

/-! Numerical cost of the exceptional set on the radial grid. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

theorem wave_room (p : k ≤ t) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p)

theorem grid_fees (p : 20 ≤ t) (a : 0 ≤ c) (b : (t:ℝ)^20*c ≤ N) :
    (t:ℝ)^10*((2*(↑(t^2:ℕ):ℝ)+2)*c+N*(1/2)^(t^2)) ≤ N := by
  have q : (20:ℝ) ≤ t := by exact_mod_cast p
  have w : (1:ℝ) ≤ t := by linarith only [q]
  have u : (t:ℝ)^20 ≤ 2^(t^2) := by exact_mod_cast wave_room p
  have z : (t:ℝ)^20*(1/2)^(t^2) ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr u
  have e : 2*(t:ℝ)^10*(2*(t:ℝ)^2+2) ≤ (t:ℝ)^20 := by
    have f : 8*(t:ℝ)^12 ≤ (t:ℝ)^20 := by
      rw [show 20 = 8+12 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) q).trans
        (le_self_pow₀ w (by decide))) (by positivity)
    linarith only [f,pow_le_pow_right₀ w (by decide : 10 ≤ 12)]
  have i : 2*(t:ℝ)^10 ≤ (t:ℝ)^20 := by
    linarith only [e,pow_nonneg (by positivity : (0:ℝ) ≤ t) 12,
      pow_nonneg (by positivity : (0:ℝ) ≤ t) 10]
  have l := (mul_le_mul_of_nonneg_right i (show (0:ℝ) ≤ (1/2)^(t^2) by positivity)).trans z
  rw [Nat.cast_pow]
  linarith only [(mul_le_mul_of_nonneg_right e a).trans b,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) N)]

end

/-! A small total radial cost excludes a large union of heavy bands. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

theorem low_loss {x d : ℝ} (s : ProbeSpace t) (p : 0 < N) (q : 0 < k)
    (md : m = k*t^3) (dp : 0 ≤ d) (cp : 0 ≤ c)
    (a : (t:ℝ)^10*c ≤ N) (b : (N:ℝ)*k*x ≤ 256*m*(d*c)) :
    x ≤ 1/10^24*d := by
  have h : 256*(10:ℝ)^24 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 256*10^24 ≤ t)
  have l : 256*(10:ℝ)^24*(t:ℝ)^3 ≤ (t:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h]) (by decide)
  have z := (mul_le_mul_of_nonneg_right l cp).trans a
  rw [md,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N*(k:ℝ) by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (show 0 ≤ (k:ℝ)*d by positivity)]

theorem WaveGrid.light [Nontrivial E] {d : ℕ} (s : ProbeSpace t)
    (w : WaveGrid N m (t^2) (t^d) ρ) (md : m = t^d*t^3) (Y : Rot E)
    (l : t^d ≤ finrank ℝ E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c) (room : (t:ℝ)^20*c ≤ N)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    LightAt Y t d := by
  intro n _ hi
  have a : 256 ≤ t^10000 := (le_trans (by decide) s.large).trans (Nat.le_self_pow (by decide) _)
  have b : 256*dR E ≤ (↑(t^d:ℕ):ℝ)*n := by
    unfold dR
    exact_mod_cast (Nat.mul_comm 256 _ ▸ (Nat.mul_le_mul_left (finrank ℝ E) a).trans hi :
      256*finrank ℝ E ≤ t^d*n)
  have cp : 0 ≤ c := (sum_nonneg (fun i h => (g i h).1)).trans fee
  have z := grid_fees (le_trans (by decide) s.large) cp room
  exact low_loss s w.size w.pos md dR_pos.le
    (sum_nonneg fun i _ => (wave_bounds w Y i).1)
    ((mul_le_mul_of_nonneg_left (w.fees Y A fee g) (by positivity)).trans z)
    (peak_mass w Y l b)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthArcResult -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Use the two initial traces on the two orders of the commutator. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

theorem grid_mixed [Nontrivial E] (s : ScalarList J K) (u : Commute J (op U))
    (x : TwoTraces J X) :
    MixedStart (startGrid J X U) true ∧ MixedStart (endGrid J X U) false := by
  refine ⟨⟨start_init s _ _,?_⟩,⟨end_init s _ _,?_⟩⟩
  · rintro (_|_|m)
    · rw [start_col,traces_first]
      exact x.1
    · exact start_bound s _ _ _ _
    exact start_bound s _ _ _ _
  rintro (_|_|m)
  · rw [end_col_norm s u,traces_first]
    exact x.1
  · rw [end_col_norm s u]
    exact x.2
  exact end_bound s _ _ _ _

theorem grid_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E)
    (s : ScalarList J K) (u : Commute J (op U)) (x : TwoTraces J X)
    (pay : (t:ℝ)^20*c ≤ (↑(t^(k+6):ℕ):ℝ))
    (ch : Charge (t^(k+6)) c (ordered (t^(k+6)) (startGrid J X U) (endGrid J X U))) :
    LightAt ⁅X,U⁆ t k := by
  have big : 6000001 ≤ t := le_trans (by decide) g.large
  have p : 12 ≤ t^(k+6) := (le_trans (by decide) big).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨ρ,a,b,e,z,d⟩ := return_scale big h₀ 1 (by decide)
  rw [Nat.cast_one,div_one] at d
  have w : WaveGrid (t^(k+6)) (t^(k+3)) (t^2) (t^k) ρ :=
    ⟨by positivity,Nat.pow_le_pow_right (by omega) (by omega),a,b,e,d⟩
  obtain ⟨A,f,o⟩ := ch
  refine w.light g (pow_add _ _ _) _ l A f pay ?_
  intro i hi
  obtain ⟨y,r⟩ := grid_mixed s u x
  exact ⟨(o i hi).1,fun v => good_signal p (start_bound s _ _) (end_bound s _ _)
    y r (start_row _ _ _) a b z (phase_norm w.size _) ((o i hi).2 v)⟩

end

/-! An explicit estimate for the exceptional mass charged to the field projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

theorem arc_bill (g : ProbeSpace t) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1) (N : ℕ) :
    (t:ℝ)^20*(144*arcDebit (t^2) N ε) ≤ N := by
  have a : (921600000000:ℝ) ≤ t := by exact_mod_cast (le_trans (by decide) g.large : 921600000000 ≤ t)
  have b : (↑(t^2:ℕ):ℝ)+1 ≤ 2*(t:ℝ)^2 := by
    rw [Nat.cast_pow]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ t by linarith only [a]) (n := 2)]
  have r : (144*4*2*100000000:ℝ)*(t:ℝ)^20*((↑(t^2:ℕ):ℝ)+1)^3 ≤ (t:ℝ)^27 := by
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3)
      (show (0:ℝ) ≤ (144*4*2*100000000:ℝ)*(t:ℝ)^20 by positivity)
    refine u.trans ?_
    linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ (t:ℝ)^26 by positivity)]
  rw [arcDebit,firstRate,tol]
  linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right r p).trans e)
    (Nat.cast_nonneg (α := ℝ) N)]

theorem arc_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E) (s : ScalarList J K)
    (x : Commute J (op X)) (u : Commute J (op U)) (a : TwoTraces J X)
    (b : ‖R‖ ≤ 1) (f : Thin (1-R) ε) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1)
    (v : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (op X) (adjoint (op X)) U)
    (w : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (adjoint (op X)) (op X) U⁻¹)
    (z : η ≤ tol) :
    LightAt ⁅X,U⁆ t k := by
  have i : ‖adjoint (op X)‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  have y := commute_adj x (scalar_skew (scalar_cases s).1)
  exact grid_light g h₀ l s u a (arc_bill g p e _)
    (orders_cost (wave_room (by omega)) b f p s (norm_op _) i x y u v w z)

end

/-! Choose an integer window for the long projected rows. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.window (a : Adjusted t d u) :
    ∃ h : ℕ, h ≤ 500000 ∧ t^13311006 ≤ u^h ∧ 10*u^h+17 ≤ Pace.Sketch.momentOrder u d := by
  have b := a.big
  have v := a.huge
  have y := Nat.lt_pow_succ_log_self (by omega : 1 < u) (t^13311006)
  refine ⟨_,?_,y.le,?_⟩
  · have e : t^13311006 < u^500000 :=
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 13311006 < 13311007)).trans_le
        (a.down (by decide))
    have w := Nat.log_lt_of_lt_pow (show t^13311006 ≠ 0 by positivity) e
    omega
  have q : u^(Nat.log u (t^13311006)+1) ≤ t^13311038 := by
    rw [pow_succ]
    have f : u ≤ t^32 := by simpa only [pow_one] using (a.up (by decide : 128*1 ≤ 4*32))
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) f).trans_eq (pow_add _ _ _).symm
  have w : 0 < t^13311038 := by positivity
  have z := Nat.mul_le_mul_right (t^13311038) (show 27 ≤ t by omega)
  rw [← pow_succ'] at z
  change 27*t^13311038 ≤ t^13311039 at z
  exact le_trans (by omega : 10*u^(Nat.log u (t^13311006)+1)+17 ≤ t^13311039)
    ((Nat.pow_le_pow_right (by omega) (by decide : 13311039 ≤ 13326000)).trans a.order_low)

end

/-! A projected pair of long row estimates in the symmetrized law. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.long_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (y : Sketch.Shield Q (units4 J K) A₀ ε) {h : ℕ} (l : h ≤ 500000)
    (j : 10*u^h+17 ≤ Pace.Sketch.momentOrder u (finrank ℝ E)) :
    (symLaw law).mean (scaledErrors u h 300000 (screen A₀ (units4 J K)) M N) ≤ 1/2 := by
  have pu := a.huge
  have i : power u 2300000 ≤ dR E := Nat.cast_le.mpr
    ((Nat.pow_le_pow_right (by omega) a.floor_log).trans (Nat.pow_log_le_self _ a.dim_pos.ne'))
  have b : power u 1600000 ≤ dR E := (Nat.cast_le.mpr (Nat.pow_le_pow_right
    (by omega : 0 < u) (by decide : 1600000 ≤ 2300000))).trans i
  have f := rank_discount (j := 0) (s := 1600000) a.huge i
    (show (0:ℝ) ≤ power u 0 by simp [power]) le_rfl (by decide)
  exact Pace.Sketch.joined_scaled a.huge a.dim (m.adjusted a).sym (Pace.Sketch.reversible_sym _) s ⟨y.bound,y.zero,y.trace⟩ x z j i b f (by omega)

end

/-! Reserve the mean error as a small fraction of the squared trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem row_price (a : Adjusted t (finrank ℝ E) u) {h : ℕ}
    {R : Fin 4 → E →L[ℝ] E}
    (g : μ.mean (scaledErrors u h 300000 R M N) ≤ 1/2) :
    μ.mean (scaledErrors u h 2 R M N) ≤ (power t 15500000)⁻¹ := by
  have f := a.big
  have q : power t 15500000 ≤ (power u 299998)^2 := by
    rw [sq,power_mul]
    exact Nat.cast_le.mpr (a.down (by decide))
  have v : 0 < power t 15500000 := power_pos (by omega) _
  rw [← one_div]
  refine le_trans ?_ (one_div_le_one_div_of_le v q)
  apply (le_div_iff₀' (v.trans_le q)).mpr
  unfold scaledErrors at g ⊢
  rw [weighted_mean] at g ⊢
  rw [← mul_assoc,← mul_assoc,← mul_pow,power_mul]
  exact g.trans (by norm_num)

end

/-! Reading the projected rows at the admissible length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

variable {u : ℕ} {Q : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem thin_price (g : ProbeSpace t) (b : t^74349000 < finrank ℝ E)
    (f : finrank ℝ Q ≤ t^74275000) : (t:ℝ)^27*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
  have l : 4 ≤ t := le_trans (by decide) g.large
  have d : 0 < dR E := by unfold dR;exact_mod_cast (show 0 < finrank ℝ E by omega)
  rw [← mul_assoc,← div_eq_mul_inv,div_le_one d]
  unfold dR
  exact_mod_cast calc
    t^27*(4*finrank ℝ Q) ≤ t^27*(t^1*t^74275000) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simpa using l) f)
    _ ≤ finrank ℝ E := by
      rw [← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by decide)).trans b.le

theorem long_light [Nontrivial E] (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u)
    (b : t^74349000 < finrank ℝ E) (f : finrank ℝ Q ≤ t^74275000)
    (z : Sketch.Shield Q (units4 J K) R (4*dR Q*(dR E)⁻¹))
    (s : ScalarList J K) (x : Commute J (op X)) (u₁ : Commute J (op U))
    (i : TwoTraces J X) (l : t^13311006 ≤ u^h)
    (w : scaledErrors u h 2 (screen R (units4 J K)) (op X) (adjoint (op X)) U ≤ 1) :
    LightAt ⁅X,U⁆ t 13311000 := by
  have p := a.big
  obtain ⟨c,d⟩ := read_errors a.huge w
  have e : (power u 2)⁻¹ ≤ tol := by unfold tol;linarith only [a.tight]
  exact arc_light g (by omega) ((Nat.pow_le_pow_right (by omega) (by decide)).trans b.le)
    s x u₁ i z.bound z.trace (mul_nonneg (mul_nonneg (by norm_num) (dR_nonneg Q))
      (inv_nonneg.mpr dR_pos.le)) (thin_price g b f)
    (fun _ j v => c.partial (j.trans l) v l)
    (fun _ j v => d.partial (j.trans l) v l) e

end

/-! For all but a small charge, a commutator has light bands at the long scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped commutatorElement

theorem FieldDesign.arc [Nontrivial E] (m : FieldDesign t p D T J K Q law η)
    (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u) (high : t^74349000 < finrank ℝ E)
    (s : ScalarList J K) (x : Commute J (op X)) (b : TwoTraces J X) :
    ∃ F : Rot E → ℝ, (∀ U, 0 ≤ F U) ∧ (symLaw law).mean F ≤ (power t 15500000)⁻¹ ∧
      ∀ U, Commute J (op U) → F U ≤ 1 → LightAt ⁅X,U⁆ t 13311000 := by
  obtain ⟨h,c,d,e⟩ := a.window
  obtain ⟨R,v⟩ := Sketch.shield Q (units4 J K)
  have z := m.long_rows a s (norm_op X) (show ‖adjoint (op X)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) v c e
  exact ⟨_,fun _ => scaledErrors_nonneg a.huge _ _,row_price a z,
    fun _ y w => long_light g a high m.rank v s x y b d w⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthCommEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Conjugate the inverse word so the Gram entry represents the desired commutator. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open scoped commutatorElement

def commFrame (P : Submodule ℝ E) (X U : Rot E) :=
  frame (op ((U⁻¹*X*U)⁻¹)*P.starProjection)

theorem comm_dot [Nontrivial E] (P : Submodule ℝ E) (X U V : Rot E) :
    ⟪commFrame P X U,commFrame P X V⟫ =
      tau (P.starProjection*op ((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)) := by
  rw [commFrame,commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,
    ← mul_assoc,tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,
    mul_assoc,← map_mul]

theorem comm_one [Nontrivial E] (P : Submodule ℝ E) (X U : Rot E) :
    ⟪commFrame P X U,frame (op (1 : Rot E))⟫ =
      tau (P.starProjection*op (U⁻¹*X*U)) := by
  rw [commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,map_one,mul_one]

theorem comm_close [Nontrivial E] {U : Rot E}
    (h : commError P.starProjection U ≤ a) (X V : Rot E) :
    |tau (P.starProjection*op ⁅X,U*V⁻¹⁆)-⟪commFrame P X U,commFrame P X V⟫| ≤ a := by
  rw [comm_dot]
  have d : ⁅X,U*V⁻¹⁆ = U*((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)*U⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [d]
  exact projected_turn h _

end

/-! Taking expectations keeps the square of the projected trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open scoped commutatorElement

variable [Nontrivial E]

omit [DecidableEq (Rot E)] in
theorem comm_center (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    |tau (P.starProjection*op X)| ≤ ‖μ.mean (commFrame P X)‖+a := by
  have d := mean_atoms μ (fun _ => tau (P.starProjection*op X))
    (fun U => ⟪commFrame P X U,frame (op (1 : Rot E))⟫) (δ := a) (by
      intro i hi
      rw [comm_one]
      have v := projected_turn (h i hi) (i.2⁻¹*X*i.2)
      rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,
        mul_inv_cancel,mul_one] at v)
  erw [μ.mean_const,← μ.mean_inner (commFrame P X) (frame (op (1 : Rot E)))] at d
  have s := inner_estimate (μ.mean (commFrame P X)) (frame_unit (1 : Rot E)).le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp s).1],
    by linarith only [(abs_le.mp d).2,(abs_le.mp s).2]⟩

theorem comm_square (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    ‖μ.mean (commFrame P X)‖^2 ≤
      (symLaw μ).mean (fun U => tau (P.starProjection*op ⁅X,U⁆))+a := by
  rw [sym_eval,← real_inner_self_eq_norm_sq]
  have d := mean_atoms μ (fun V => μ.mean (fun U => tau (P.starProjection*op ⁅X,U*V⁻¹⁆)))
    (fun V => ⟪commFrame P X V,μ.mean (commFrame P X)⟫) (δ := a) (by
      intro j _
      erw [real_inner_comm (μ.mean (commFrame P X)) (commFrame P X j.2),
        μ.mean_inner (commFrame P X) (commFrame P X j.2)]
      exact mean_atoms _ _ _ (fun i hi => comm_close (h i hi) X _))
  erw [← μ.mean_inner (commFrame P X) (μ.mean (commFrame P X))] at d
  linarith only [(abs_le.mp d).1]

end

/-! The cost of exceptional atoms is below the squared projected trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem comm_gain (big : 120000000 ≤ t) (lo : k ≤ 7700000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) (r : a^2 ≤ b+(tower t 10000)⁻¹)
    (p : δ ≤ (power t 15500000)⁻¹) :
    invPower t (k+k+1000) ≤ b-δ := by
  have q : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := (seed_algebra big (by omega : k ≤ 40000000) h).trans r
  have j (i : ℕ) (d : k+k+1 < i) := invPower_gain q d (by norm_num : (3:ℝ) ≤ 6000001)
  change δ ≤ invPower t 15500000 at p
  linarith only [j 100000000 (by omega),j 15500000 (by omega),j (k+k+1000) (by omega),p,u,v]

end

/-! A single atom attains the target trace and the required projection estimates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped commutatorElement

theorem comm_atom [Nontrivial E] (big : 120000000 ≤ t) (lo : k ≤ 7700000)
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ (tower t 10000)⁻¹)
    (x : invPower t k ≤ |tau (P.starProjection*op X)|)
    {F : Rot E → ℝ} (p : ∀ U, 0 ≤ F U) (a : (symLaw μ).mean F ≤ (power t 15500000)⁻¹) :
    ∃ i ∈ (symLaw μ).atoms, F i.2 ≤ 1 ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op ⁅X,i.2⁆)| := by
  have v := comm_gain big lo (x.trans (comm_center h X)) (comm_square h X) a
  let f := fun U : Rot E => tau (P.starProjection*op ⁅X,U⁆)
  obtain ⟨i,u,b⟩ := max_mark (symLaw μ) (fun V => f V-F V)
  have d : (symLaw μ).mean (fun V => f V-F V) = (symLaw μ).mean f-(symLaw μ).mean F := by
    simp only [Law.mean,smul_sub,sum_sub_distrib]
  rw [d] at b
  have r := v.trans b
  have e : f i.2 ≤ 1 := (le_abs_self _).trans (by
    simpa only [strength,pow_one] using (strength_unit P ⁅X,i.2⁆ 1).2)
  have y := invPower_pos (by omega : 6000001 ≤ t) (k+k+1000)
  exact ⟨i,u,by linarith only [y,e,r],(r.trans (sub_le_self _ (p _))).trans (le_abs_self _)⟩

end

/-! The spectral spreading step on the surviving subspace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.spreads (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t 26789110)) Q P) :
    SpreadStep (relatives s B) T J P t n (reachField η (tower t 26789110)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  intro l h _ X x b k lo e
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  obtain ⟨i,r,j,f⟩ := comm_atom z.big (lo.trans (by decide)) c e p y
  have t₁ := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn h x t₁,v i.2 (word_central z.left t₁) j,f⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end
