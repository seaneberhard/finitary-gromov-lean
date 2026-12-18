/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealPhase
public import PowerGap.ScalarDeviation

/-! The directions of nearly scalar powers give a phase path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

def powerPhase (J : E →L[ℝ] E) (V : Rot E) (j : ℕ) :=
  unitPhase (rotTrace J (V^j)).arg

def FlatPowers (J : E →L[ℝ] E) (V : Rot E) (H : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ H, 1-bias J (V^j) ≤ ε^2

theorem power_phase_error (s : ScalarList J K) (f : FlatPowers J V H ε) (le : j ≤ H) :
    ‖rotTrace J (V^j)-powerPhase J V j‖ ≤ ε^2 := by
  rw [powerPhase,unitPhase_error,abs_of_nonpos (sub_nonpos.mpr (rotTrace_bound s _)),neg_sub]
  exact f j le

theorem power_phase_real (V : Rot E) (j : ℕ) : (powerPhase 0 V j).im = 0 :=
  unitPhase_real (by simp [rotTrace,ctau_zero])

variable [Nontrivial E]

theorem power_phase_path (s : ScalarList J K) (f : FlatPowers J V H ε)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) : PhasePath H (6*ε) (powerPhase J V) := by
  let z := fun i : ℕ => rotTrace J (V^i)
  let u := powerPhase J V
  have a (i : ℕ) : ‖u i‖ = 1 := unitPhase_norm _
  have b (i : ℕ) : ‖z i‖ ≤ 1 := rotTrace_bound s _
  have c (i : ℕ) (hi : i ≤ H) : ‖z i-u i‖ ≤ ε^2 := power_phase_error s f hi
  refine ⟨a,?_,by positivity,by linarith,?_⟩
  · simp [powerPhase,rotTrace,ctau_one (scalar_skew (scalar_cases s).1),unitPhase_zero]
  intro i j e
  have d : ‖z (i+j)-z i*z j‖ ≤ 2*ε := by
    simp only [z,pow_add]
    exact near_multiplicative s nn (f i (by omega)) _
  have g : ‖z i*z j-u i*z j‖ ≤ ε^2 := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b j)).trans (c i (by omega))
  have l : ‖u i*z j-u i*u j‖ ≤ ε^2 := by
    rw [← mul_sub,norm_mul,a,one_mul]
    exact c j (by omega)
  have m := c (i+j) e
  rw [norm_sub_rev] at m
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z (i+j)) _).trans ((add_le_add m
    ((norm_sub_le_norm_sub_add_norm_sub _ (z i*z j) _).trans (add_le_add d
      ((norm_sub_le_norm_sub_add_norm_sub _ (u i*z j) _).trans (add_le_add g l))))).trans ?_)
  nlinarith only [tiny,nn]

theorem power_phase_approx (s : ScalarList J K) (f : FlatPowers J V (2*H) ε)
    (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (J = 0 → z.im = 0) ∧
      ∀ i ≤ H, ‖rotTrace J (V^i)-z^i‖ ≤ 25*ε := by
  have p := power_phase_path s f nn tiny
  by_cases h : J = 0
  · subst J
    refine ⟨powerPhase 0 V 1,p.unit 1,fun _ => power_phase_real V 1,?_⟩
    intro i hi
    have l : i ≤ 2*H := by omega
    rw [← p.real (fun j _ => power_phase_real V j) i l]
    exact (power_phase_error s f l).trans (by nlinarith)
  obtain ⟨z,a,b⟩ := p.approx pos
  refine ⟨z,a,fun h' => (h h').elim,?_⟩
  intro i hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (powerPhase J V i) _).trans ?_
  exact (add_le_add (power_phase_error s f (show i ≤ 2*H by omega)) (b i hi)).trans
    (by nlinarith)

end Sketch
end BGT.Gap.Power.Rotations
