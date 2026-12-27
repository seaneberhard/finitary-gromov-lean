/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontStableCompose

/-! A comparison law that absorbs every atom inherits the approximate symmetries of the absorbed law. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]


theorem mean_atoms (μ : Law E) (F G : Rot E → ℝ)
    (p : ∀ i ∈ μ.atoms, |F i.2-G i.2| ≤ δ) : |μ.mean F-μ.mean G| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (μ.pos _ hi)]
    exact mul_le_mul_of_nonneg_left (p i hi) (μ.pos _ hi)
  rw [← sum_mul,μ.total,one_mul]

theorem mixed_laws (μ ν : Law E) (F : Rot E → Rot E → ℝ) :
    μ.mean (fun U => ν.mean (fun V => F U V)) =
      ν.mean (fun V => μ.mean (fun U => F U V)) := by
  simp only [Law.mean,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem absorb_test (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1) (Y : Rot E) :
    |μ.mean (fun U => testProd z w₁ (Y*U)) -
      μ.mean (fun U => ν.mean (fun V => testProd z w₁ (Y*(V*U))))| ≤ δ := by
  rw [mixed_laws μ ν]
  refine le_trans ?_ (mean_atoms ν (fun _ => μ.mean (fun U => testProd z w₁ (Y*U)))
    (fun V => μ.mean (fun U => testProd z w₁ (Y*(V*U))))
    fun i hi => StableTest.after (h i hi) ord l r Y)
  rw [Law.mean_const]

theorem StableTest.transfer (m : StableTest ν X k ε)
    (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ) :
    StableTest μ X k (δ+ε+δ) := by
  intro I _ ord z w l r
  have a := absorb_test h ord l r 1
  simp only [one_mul] at a
  have b := mean_atoms μ (fun U => ν.mean (fun V => testProd z w (V*U)))
    (fun U => ν.mean (fun V => testProd z w (X*(V*U))))
    fun i _ => m.before ord l r i.2
  have c := absorb_test h ord l r X
  rw [abs_sub_comm] at c
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add a b)) c)

end Front
end BGT.Gap.Power.Rotations
