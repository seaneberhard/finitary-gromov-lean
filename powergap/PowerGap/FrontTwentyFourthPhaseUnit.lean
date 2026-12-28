/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFourthReturnFlat
public import PowerGap.FrontProjected
public import PowerGap.CorrectUnit

/-! A nearly scalar power on a large subspace is close there to a unit complex scalar. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentyFourth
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

end TwentyFourth
end Front
end BGT.Gap.Power.Rotations
