/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhReturnFlat
public import PowerGap.ScreenCard

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^2640741)
    (pair : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → |⟪v x,v y⟫| ≤ invPower t 816978 ∨
      Resonance J (t^751000) ((f x)⁻¹*f y)) :
    s'.card ≤ 2^(finrank ℝ E*t^1006795) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have q : t^751000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 250000) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  have d := degree_price big (le_refl (t^751000)) (finrank ℝ E) 250000
  exact detect_card (i:=816976) (j:=1006791) big w s s' f safe thin v unit dim size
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
    (safe : ReturnFamily J (2^(t^944000)) (t^480000) (invPower t 1200) s' f)
    (thin : ThinFamily s' f J)
    (dim : finrank ℝ E ≤ t^3000001)
    (pair : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → Resonance J (t^480000) ((f x)⁻¹*f y)) :
    s'.card ≤ 2^(finrank ℝ E*t^480128) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have q : t^480000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 100) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  have d := degree_price big (le_refl (t^480000)) (finrank ℝ E) 100
  have size : finrank ℝ ℝ ≤ finrank ℝ E*t^480124 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  exact detect_card (i:=10) (j:=480124) big w s s' f safe thin (fun _ => (1:ℝ))
    (fun _ _ => norm_one) dim size
    (by decide : 2+(100+480000+19) ≤ 480124) (by decide) (by decide) (by decide) d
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
    (dim : finrank ℝ E ≤ t^71300000) (size : finrank ℝ F ≤ finrank ℝ E*t^71300000)
    (large : 2^(finrank ℝ E*t^27183465) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^20277000) ((f x)⁻¹*f y) ∧
      invPower t 22058406 < |⟪v x,v y⟫| := by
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
    (safe : ReturnFamily J (heightN t 25488000) (t^12960000) (invPower t 32400) s' f)
    (thin : ThinFamily s' f J) (dim : finrank ℝ E ≤ t^71300000)
    (large : 2^(finrank ℝ E*t^12963456) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^12960000) ((f x)⁻¹*f y) := by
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

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
