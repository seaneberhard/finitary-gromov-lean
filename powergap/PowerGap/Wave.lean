/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.WalkEscape

/-! Finite speed smoothing by the wave recurrence. Pair energy is constant
because each update reflects one vector about the mean of the other.
The calculation requires inverse permutations only on the support. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι]
  {P : Law G} {n r : ℕ} {C : ℝ}

variable (U : Moves P ι)

def mean (f : ι → ℝ) := P.meanVec (fun s => U.move s f)

def pair (f g : ι → ℝ) := P.avg (fun s => len (U.move s f - g)^2)

def step (f g : ι → ℝ) := (2:ℝ) • mean U g - f

theorem drift_eq (f : ι → ℝ) : U.drift f = mean U f - f := by
  funext i
  simp only [Moves.drift,Moves.jump,mean,Law.meanVec,Pi.sub_apply,P.sub,P.const]

theorem drift_add (f g : ι → ℝ) : U.drift (f+g) = U.drift f + U.drift g := by
  have e (s : G) : U.jump (f+g) s = U.jump f s + U.jump g s := by
    simpa using U.jump_add f g 1 s
  funext i
  simp only [Moves.drift,Law.meanVec,e,Pi.add_apply,P.add]

theorem drift_zero : U.drift 0 = 0 := by
  have a := drift_add U 0 0
  rw [add_zero] at a
  exact (left_eq_add.mp a)

theorem step_diff (f g : ι → ℝ) :
    (2:ℝ) • U.drift g = (step U f g - g) - (g-f) := by
  rw [step,drift_eq,two_smul,two_smul]
  abel

theorem pair_eq (f g : ι → ℝ) :
    pair U f g = len f^2 + len g^2 - 2 * (g ⬝ᵥ mean U f) := by
  unfold pair mean
  simp_rw [len_sub_sq,U.move_len,dotProduct_comm _ g,P.sub,P.mul,P.const,P.dot_mean]

theorem pair_step (f g : ι → ℝ) : pair U g (step U f g) = pair U g f := by
  rw [pair_eq,pair_eq,step,len_sub_sq,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2),
    sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,dot_self,
    dotProduct_comm f]
  ring

variable [Group G] [DecidableEq G] (W : Window P ι r)

theorem pair_comm (sym : P.Symm) {f : ι → ℝ} (hf : W.Supported r f) (g : ι → ℝ) :
    pair W.toMoves g f = pair W.toMoves f g := by
  unfold pair
  rw [← sym (fun s => len (W.move s f - g)^2)]
  apply P.congr
  intro s hs
  rw [← W.move_len s (W.move s⁻¹ f - g)]
  have e : W.move s (W.move s⁻¹ f - g) = f - W.move s g := by
    rw [Moves.move,mulVec_sub]
    exact congrArg (· - W.move s g) (W.inverse hf _ hs)
  rw [e,len_comm]

theorem support_mean {f : ι → ℝ} (hf : W.Supported n f) (room : n ≤ r) :
    W.Supported (n+1) (mean W.toMoves f) := by
  intro i hi
  by_contra out
  have a : f i = 0 := by
    by_contra bad
    exact out (W.larger hf (by omega) i bad)
  have b : W.lazy f i = 0 := by
    by_contra bad
    exact out (W.lazy_support room hf i bad)
  rw [Moves.lazy,drift_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,a] at b
  exact hi (by linarith)

theorem support_step {f g : ι → ℝ} (hf : W.Supported n f) (hg : W.Supported n g)
    (room : n ≤ r) : W.Supported (n+1) (step W.toMoves f g) := by
  intro i hi
  by_contra out
  have a : f i = 0 := by by_contra bad; exact out (W.larger hf (by omega) i bad)
  have b : mean W.toMoves g i = 0 := by by_contra bad; exact out (support_mean W hg room i bad)
  simp [step,a,b] at hi

theorem support_add {f g : ι → ℝ} (hf : W.Supported n f) (hg : W.Supported n g) :
    W.Supported n (f+g) := by
  intro i hi
  by_contra out
  have a : f i = 0 := by by_contra bad; exact out (hf _ bad)
  have b : g i = 0 := by by_contra bad; exact out (hg _ bad)
  simp [a,b] at hi

theorem pair_bound (ctrl : P.Controls C) {f : ι → ℝ} (hf : W.Supported r f)
    (g : ι → ℝ) : len (g-f) ≤ sqrt (C * pair W.toMoves f g) := by
  have b := ctrl (fun s => len (W.move s f - g)^2) (fun _ _ => sq_nonneg _) 1 W.unit
  rw [W.on_center hf,len_comm] at b
  exact (le_sqrt (len_nn _) ((sq_nonneg _).trans b)).mpr b

end BGT.Gap.Power.Wave
