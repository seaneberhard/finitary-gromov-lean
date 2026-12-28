/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietPath
public import PowerGap.FrontGate

/-! Lift a finite chain of tests to the complementary summand. -/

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
open scoped Classical
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y b : ℕ} {t : Finset I}

variable {m : Model Pᗮ} {f : I → m.Letters}

variable {U V : m.idx → Prop}

def Model.rightMask (m : Model Pᗮ) (V : m.idx → Prop) :
    ((Model.single P).combine m).idx → Prop :=
  Sum.elim (fun _ => False) V

theorem QuietLink.right (cap : QuietLink s m f p b U V) (D : I → Rot P) :
    QuietLink s ((Model.single P).combine m) (joined D m f) p b
      (m.rightMask U) (m.rightMask V) := by
  intro K _ u Y w a
  let g := fun i => (Model.single P).rightPart m (Y i)
  have price₂ := cap u g
    (fun i hi => (w i hi).push ((Model.single P).rightPart m) rfl (fun _ _ _ => rfl))
    (fun j hj => a (.inr j) hj)
  obtain ⟨idx,hidx,ok⟩ := realization u (fun i => op (m.act (m.mask V (g i)))) (1/4000)
  refine cells.bound ⟨idx,hidx.trans price₂,?_⟩
  intro i hi j hj ne e
  apply (((Model.single P).combine m).metric _ _ _ (by norm_num)).mpr
  rintro (k|k)
  · simp [Model.mask,Model.rightMask]
  exact (m.metric _ _ _ (by norm_num : (0:ℝ) ≤ 1/4000)).mp (ok i hi j hj ne e) k

theorem QuietPath.right (cap : QuietPath s m f p b k U V) (D : I → Rot P) :
    QuietPath s ((Model.single P).combine m) (joined D m f) p b k
      (m.rightMask U) (m.rightMask V) := by
  induction k generalizing U with
  | zero =>
    rw [path_start] at cap ⊢
    exact cap.right D
  | succ k ih =>
    rw [path_step] at cap ⊢
    obtain ⟨L,h,h'⟩ := cap
    exact ⟨_,h.right D,ih h'⟩

theorem QuietPath.lift (cap : QuietPath s m f p b k (Flag s m f q) (fun _ => True))
    (D : I → Rot P) :
    QuietPath s ((Model.single P).combine m) (joined D m f) p b k
      (Flag s _ (joined D m f) q) (onRight m) := by
  refine (cap.right D).relax Subset.rfl ?_ le_rfl
  rintro (j|j) h
  · exact False.elim h
  exact h

end Front
end BGT.Gap.Power.Rotations
