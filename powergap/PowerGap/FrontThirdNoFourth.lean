/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirdThreeMass

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Third

/-! Exact scaling of the variance terms, the first covariance and the displacement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {v : C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem scale_energy (r : ℝ) (v : C₀ → E) :
    ∑ i, ‖r • v i‖^2 = r^2 * ∑ i, ‖v i‖^2 := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem FrameBound.scale (h : FrameBound v a) (r : ℝ) :
    FrameBound (fun i => r • v i) (r^2*a) := by
  intro y
  simp only [real_inner_smul_left,mul_pow,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [Fintype C₀] in
theorem scale_purity (e : C₀ ≃ A₀ × B₀) (v : C₀ → E) (r : ℝ) :
    purity e (fun i => r • v i) = (r^2)^2 * purity e v := by
  let w : C₀ → E := fun i => r • v i
  have a (j : A₀ × A₀) : mixedRows e w w j = r^2 • mixedRows e v v j := by
    rw [mixedRows,mixedRows,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,TensorProduct.smul_tmul,tmul_smul,smul_smul,sq]
  rw [← mixedMass_self,← mixedMass_self e v,mixedMass,mixedMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [a,norm_smul,mul_pow,Real.norm_of_nonneg (sq_nonneg _)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq D₀]
    {b₀ : OrthonormalBasis D₀ ℝ E} {u : (Ω → D₀) → E} {D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem Steady.scale (h : Steady D b₀ u δ) (p : 0 ≤ a) :
    Steady D b₀ (fun i => a • u i) (a*δ) := by
  have e : pack (rowBasis Ω D₀) (fun i => a • u i) = a • pack (rowBasis Ω D₀) u := by
    simp only [pack,TensorProduct.smul_tmul,tmul_smul,smul_sum]
  intro U hu
  rw [motion,e,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h U hu) p

end

/-! Renormalization after the two contractions, with explicit allowance for the mass lost. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem normalization {m c : ℝ} (p : 0 < c) (h : 1 ≤ c*m) :
    ∃ r : ℝ, 0 < r ∧ r^2*m = 1 ∧ r^2 ≤ c := by
  have mp : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le h) p.le
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt mp.le,inv_mul_cancel₀ mp.ne']
  rw [inv_pow,Real.sq_sqrt mp.le,← one_div,div_le_iff₀ mp]
  exact h

theorem normalization_cut {d : ℕ} (big : 120000000 ≤ t) (high : t^59812600 < d)
    (m : a^2 ≤ (d:ℝ)*power t 21900000) :
    a^2*(3/(d:ℝ))^2 ≤ invPower t 35000000 := by
  have b : 6000001 ≤ t := by omega
  have e : power t 59812600 ≤ (d:ℝ) := Nat.cast_le.mpr high.le
  have p := (power_pos b _).trans_le e
  refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
  rw [show (d:ℝ)*power t 21900000*(3/(d:ℝ))^2 = 9*power t 21900000*(d:ℝ)⁻¹ by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (power_pos b _) e)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (power_pos b _).le)).trans
    (power_inv_gain b (by decide) (by norm_num))

theorem normalization_margin (big : 120000000 ≤ t) :
    power t 34500000 * invPower t 35000000 ≤ 1/8 ∧
    invPower t 35000000 ≤ invPower t 34499699 := by
  have b : 6000001 ≤ t := by omega
  exact ⟨(power_inv_bound b (by decide : 34500000+1 ≤ 35000000)).trans
    ((invPower_tiny b le_rfl).trans (by norm_num)),invPower_mono b (by decide)⟩

end

/-! The normalized tensor has small proper cuts and a weakly flat first marginal. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

theorem normalized_tensor {d : ℕ} (big : 120000000 ≤ t) (high : t^59812600 < d)
    (h : TripleFlat z (3/(d:ℝ))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀))
    (m : a^2 ≤ (d:ℝ)*power t 21900000) (en : a^2 * ∑ x, ‖u x‖^2 = 1) :
    power t 34500000 * ‖mat (raw (fun x => a • u x))‖ ≤ 1/8 ∧
    ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) (fun x => a • u x) ≤ invPower t 34499699 := by
  have e := normalization_cut big high m
  obtain ⟨l,q⟩ := normalization_margin big
  refine ⟨?_,?_⟩
  · have f := ((h.first_bound w eq).scale a).op (by positivity)
    exact (mul_le_mul_of_nonneg_left (f.trans e) (power_pos (by omega) _).le).trans l
  intro o ho
  rw [scale_purity]
  refine (mul_le_mul_of_nonneg_left (h.cuts w eq o ho) (sq_nonneg _)).trans ?_
  rw [show (a^2)^2*((3/(d:ℝ))^2*∑ x, ‖u x‖^2) =
      a^2*(3/(d:ℝ))^2 * (a^2*∑ x, ‖u x‖^2) by ring,en,mul_one]
  exact e.trans q

end

/-! The gain in the normalized motion still fits within the tolerance of the second sign test. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem normal_motion {d : ℕ} (big : 120000000 ≤ t) (dim : (d:ℝ) ≤ testScale t)
    (p : 0 ≤ ε) (m : a^2 ≤ (d:ℝ)*power t 21900000) :
    a*(testScale t^30*ε) ≤ testScale t^60*ε := by
  have b : 6000001 ≤ t := by omega
  have f : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  have l := (pair_room big).2
  have vp := (pair_room big).1
  have x : power t 21900000 ≤ testScale t :=
    (power_mono b (by decide : 21900000 ≤ (61173000:ℕ))).trans
      (l.1.trans ((le_self_pow₀ (by linarith : 1 ≤ pairScale t)
        (by decide : (11:ℕ) ≠ 0)).trans l.2))
  have w : a ≤ testScale t := le_of_sq_le_sq (m.trans
    ((mul_le_mul dim x (power_pos b _).le (by linarith)).trans_eq (sq _).symm)) (by linarith)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ ap (by decide)))

theorem enough_mass {d : ℕ} (big : 120000000 ≤ t)
    (p : invPower t 7300000 < a) (e : a^3 ≤ (d:ℝ)*b) :
    1 ≤ (d:ℝ)*power t 21900000*b := by
  have h : 6000001 ≤ t := by omega
  have u := (pow_le_pow_left₀ (invPower_pos h _).le p.le 3).trans e
  rw [invPower_pow,invPower,← one_div,div_le_iff₀ (power_pos h _)] at u
  rw [mul_right_comm]
  exact u

end

/-! The normalized four-slot contraction is incompatible with the second sign test. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem ThreeIndex.card (w : ThreeIndex i₀ j₀ k₀) : Fintype.card Ω = 3 := by
  have e : univ = ({i₀,j₀,k₀} : Finset Ω) := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact w.all x
  rw [← card_univ,e]
  simp [w.ab,w.ac,w.bc]

theorem Selected.no_fourth (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^61687700) (stop : k+37 ≤ t)
    (h : TripleFlat y (3/(finrank ℝ E:ℝ))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ j, x j = doubleRow b₀ y (j i₀) (j j₀) (j k₀))
    (support : ∀ j, x j ∈ Pᗮ)
    (mass : 1 ≤ (finrank ℝ E:ℝ)*power t 21900000 * ‖raw y‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^30 * tightTime t k η i)) : False := by
  have big := z.big
  have fp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos (by omega) 59812600).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨a,ap,j,m⟩ := normalization (mul_pos fp (power_pos (by omega) _)) mass
  rw [← w.energy eq] at j
  obtain ⟨fl,cuts⟩ := normalized_tensor z.big z.high h w eq m j
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have v := (move.scale ap.le).relax (normal_motion big z.test_room.2.1 tp m)
  refine d.forbid_cuts z cap stop d.same ((scale_energy a x).trans j)
    (fun i => Pᗮ.smul_mem _ (support i)) v ?_ fl cuts
  rw [w.card]
  exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) t)

end

end Third
end Front
end BGT.Gap.Power.Rotations
