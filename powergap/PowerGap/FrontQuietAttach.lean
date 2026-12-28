/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietLift
public import PowerGap.FrontGate

/-! A failed test permits an additional cover after all complementary coordinates are quiet. -/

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
variable [DecidableEq (Rot E)]

variable {m : Model Pᗮ} {f : I → m.Letters}

theorem QuietPath.add_corner (cap : QuietPath s m f p b k (Flag s m f q) (fun _ => True))
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (follow : Approx s B (fun i => ((Model.single P).combine m).act (joined D m f i)) Z ρ)
    (poor : ¬ RichCorner s B P p b) :
    QuietPath s ((Model.single P).combine m) (joined D m f) p b (k+1)
      (Flag s _ (joined D m f) q) (fun _ => True) := by
  apply (cap.lift D).extend
  intro K _ u Y w a
  simp only [Model.mask_all]
  let S := ((relatives s B)^(p^4)).filter (fun X => Quiet P X (((p:ℝ)^7)⁻¹))
  obtain ⟨_,gap,slack⟩ := quiet_scale big tiny
  refine net_price (D:=S) ?_ ?_
  · intro i hi
    obtain ⟨X,hx,c⟩ := follow.word (((Model.single P).combine m).act_written (w i hi))
    rw [Nat.cast_pow] at c
    let G := ((Model.single P).combine m).act (Y i)
    have dist : ud G (pair P (Y i (.inl ())) 1) ≤ ((p:ℝ)^8)⁻¹ := by
      let x := Y i (.inl ())
      have first : ‖op x - op x‖ ≤ ((p:ℝ)^8)⁻¹ := by rw [sub_self,norm_zero]; positivity
      let y := (Model.single P).rightPart m (Y i)
      have last : ‖op (m.act y)-op (1 : Rot Pᗮ)‖ ≤ ((p:ℝ)^8)⁻¹ := by
        rw [← map_one m.act]
        exact (m.metric _ _ _ (by positivity)).mpr fun j => a (.inr j) trivial i hi
      exact pair_bound first last
    refine ⟨X,mem_filter.mpr ⟨hx,Y i (.inl ()),?_⟩,c.trans gap⟩
    refine (ud.tri X G _).trans ?_
    rw [ud.symm X]
    exact (add_le_add c dist).trans slack
  intro U h sep
  by_contra! v
  exact poor ⟨U,h.trans (filter_subset _ _),sep,v,fun _ x => (mem_filter.mp (h x)).2⟩

end Front
end BGT.Gap.Power.Rotations
