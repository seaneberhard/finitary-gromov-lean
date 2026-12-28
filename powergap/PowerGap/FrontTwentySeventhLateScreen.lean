/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhStrongLaw
public import PowerGap.FrontTwentySeventhTwirlEnd

/-! One projected space with two different commutator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh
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

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem stable_conjugate {μ : Law E}
    (h : ∀ i ∈ μ.atoms, commError M i.2 ≤ ε) :
    ‖μ.mean (carryOp M)-M‖ ≤ ε := by
  have e : μ.mean (carryOp M)-M =
      ∑ i ∈ μ.atoms, μ.mass i • (carryOp M i.2-M) := by
    simp only [Law.mean,smul_sub,sum_sub_distrib,← sum_smul,μ.total,one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*ε) ?_).trans_eq ?_
  · intro i hi
    rw [norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
    apply mul_le_mul_of_nonneg_left _ (μ.pos i hi)
    have u := h i hi
    rw [commError,← op_right i.2⁻¹,sub_mul,mul_assoc M,← map_mul,
      mul_inv_cancel,map_one,mul_one,norm_sub_rev] at u
    exact u
  rw [← Finset.sum_mul,μ.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem near_conjugate (h : ‖N-M‖ ≤ ε) (k : commError M X ≤ ε) : commError N X ≤ 3*ε := by
  have e : N*op X-op X*N = (N-M)*op X + (M*op X-op X*M) - op X*(N-M) := by
    rw [sub_mul,mul_sub]
    abel
  rw [commError,e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [op_right,op_left]
  unfold commError at k
  linarith only [h,k]

theorem two_averages {ν : Law E} (big : 120000000 ≤ t) (Q : Submodule ℝ E)
    (first : ν.Compares D (sideErr t) (sideErr t) (sideErr t))
    (words : ∀ i ∈ μ.atoms, i.2 ∈ D)
    (next : μ.Compares T (earlyErr t) (earlyErr t) (earlyErr t)) :
    Fixed D id ((together μ ν).mean (tilted Q)) (24*sideErr t) ∧
    Fixed T id ((together μ ν).mean (tilted Q)) (8*earlyErr t) := by
  have p : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have q : 0 ≤ earlyErr t := (inv_pos.mpr (tower_pos _ _)).le
  have g : Fixed D id (ν.mean (tilted Q)) (8*sideErr t) :=
    fun _ x => (tilted_fix Q first p p _ x).trans (side_accuracy big)
  have close := stable_conjugate (μ:=μ) (M:=ν.mean (tilted Q)) (fun i hi => g _ (words i hi))
  have key : (together μ ν).mean (tilted Q) = μ.mean (carryOp (ν.mean (tilted Q))) := by
    rw [together_eval]
    exact congrArg μ.mean (funext (fun U => carryOp_mean ν Q.starProjection U))
  rw [key]
  constructor
  · intro U h
    exact (near_conjugate close (g _ h)).trans (by linarith)
  intro U h
  exact (carryOp_fix (mean_norm ν (tilted_bound Q)) next q q U h).trans (early_accuracy big)

theorem FieldDesign.later_shield
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n l q : ℕ)
    (apart : heightN t 25850000*n ≤ l) :
    ∃ P, Shield (relatives s B) t l q Q P ∧
      Fixed ((relatives s B)^(heightN t 150000*n*q)) id P.starProjection (tower t 25650000)⁻¹ := by
  have b := z.big
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨ν,v,f⟩ := side_law b z.dim o l q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 75000)
  obtain ⟨μ,w,e⟩ := early_law b z.dim o n q
  have small : LawWords μ (relatives s B) (heightN t 70000*l*q) := by
    intro i hi
    exact pow_subset_pow_right o (Nat.mul_le_mul_right _ (apart.trans
      (Nat.le_mul_of_pos_left l (height_pos t 70000)))) (w _ hi)
  obtain ⟨g,h⟩ := two_averages b Q f small e
  obtain ⟨u,c⟩ := broad_price b z.dim
  have d := (precise_price b z.dim).2
  obtain ⟨P,w₀,c₀,h₀⟩ := screen_twice (together μ ν) Q (inv_pos.mpr (tower_pos t 20000)) u g c h d
  refine ⟨P,⟨w₀.rank b z.high m.rank,c₀,together μ ν,w₀,?_⟩,h₀⟩
  have price : heightN t 70000*l*q+heightN t 75000*l*q ≤ heightN t 80000*l*q := by
    rw [← add_mul,← add_mul]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    refine (Nat.add_le_add_right (height_le b (by decide : 70000 ≤ 75000)) _).trans ?_
    rw [← two_mul]
    exact height_factor b le_rfl (by decide) (by decide) (by decide)
  exact fun i hi => pow_subset_pow_right o price (together_words small v i hi)

theorem FieldDesign.second_platform
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26225772) :
    ∃ l P μ A C, heightN t 25850000*n ≤ l ∧
      Platform (relatives s B) T t l (reachField η (tower t 26268770)) Q P μ A C ∧
      Fixed ((relatives s B)^(heightN t 150000*n*reachField η (tower t 26268770))) id
        P.starProjection (tower t 25650000)⁻¹ := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨l,A,C,apart,pair⟩ := m.later_pair z g pn sn
  let q := reachField η (tower t 26268770)
  obtain ⟨P,v,c⟩ := m.later_shield z n l q apart
  obtain ⟨μ,w,h⟩ := side_law z.big z.dim (rel_one z.ne) l q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z pair.pos h
  exact ⟨l,P,μ,A,C,apart,⟨pair,v,w,f⟩,c⟩

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
