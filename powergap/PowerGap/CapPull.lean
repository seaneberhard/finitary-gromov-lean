/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapChoose

/-! Pulling a bound on fine cells through the approximating model. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ}
    {u : Model E} {d f : Finset u.idx}

variable {Base β γ : ℕ}

variable {ν : ℝ}

theorem Admits.lift_words (a : Admits LinearIsometry.id C G m δ) (e : 0 ≤ δ)
    (x : X ∈ C^j) : ∃ U ∈ (symmetric G)^(j*m), ud U X ≤ (j:ℝ)*δ := by
  have sub : C ⊆ symmetric C := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  obtain ⟨Y,y,g⟩ := a.word e (pow_subset_pow_left sub x)
  exact ⟨Y,y,ContinuousLinearMap.opNorm_le_bound _ (by positivity) g⟩

theorem Admits.price_cells (a : Admits LinearIsometry.id C G m δ) (e : 0 ≤ δ)
    (short : (j:ℝ)*δ ≤ ν) (pos : 0 ≤ κ) (fine : κ+2*((j:ℝ)*δ) ≤ ε)
    (pay : FineCells ((symmetric G)^(j*m)) κ (2*ν) (2^Base)) :
    FineCells (C^j) ε ν (2^Base) := by
  intro S inside sep X x close
  choose Y word near using fun i : ↥S => a.lift_words e (inside i.2)
  have dist (i r : ↥S) (h : i ≠ r) : κ < ud (Y i) (Y r) := by
    have z := sep _ i.2 _ r.2 (fun e => h (Subtype.ext e))
    have l := three_distances (op i.1) (op r.1) (op (Y i)) (op (Y r))
    have b := near i
    have c := near r
    rw [ud.symm] at b c
    unfold ud at b c z ⊢
    linarith only [z,l,b,c,fine]
  have inj : Function.Injective Y := by
    intro i r w
    by_contra h
    have d := dist i r h
    rw [w] at d
    unfold ud at d
    rw [sub_self,norm_zero] at d
    exact pos.not_gt d
  rw [← card_attach (s:=S),← card_image_of_injective _ inj]
  refine pay _ ?_ ?_ (Y ⟨X,x⟩) (mem_image_of_mem Y (mem_attach _ _)) ?_
  · intro U u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact word i
  · intro U u V v e
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨r,_,rfl⟩ := mem_image.mp v
    exact dist i r (fun eq => e (congrArg Y eq))
  · intro U u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    have z := close _ i.2
    refine (ud.tri _ i.1 _).trans ((add_le_add (near i) (ud.tri _ X _)).trans ?_)
    have b := (ud.symm _ _).trans_le (near ⟨X,x⟩)
    change ud X (Y ⟨X,x⟩) ≤ _ at b
    linarith only [b,z,short]

theorem Admits.model_cover (a : Admits LinearIsometry.id C G m δ) (e : 0 ≤ δ)
    (len : j*m ≤ l) (fit : (j:ℝ)*δ+((l:ℝ)^100)⁻¹ ≤ η)
    (cover : ∀ X ∈ (symmetric G)^l, ∃ Z ∈ W, ‖op X-Z‖ ≤ ((l:ℝ)^100)⁻¹) :
    ∀ X ∈ C^j, ∃ Z ∈ W, ‖op X-Z‖ ≤ η := by
  intro X x
  obtain ⟨Y,y,g⟩ := a.lift_words e x
  obtain ⟨M,i,h⟩ := cover Y (pow_subset_pow_right (mem_insert_self _ _) len y)
  exact ⟨M,i,(norm_sub_le_norm_sub_add_norm_sub _ (op Y) _).trans
    ((add_le_add ((norm_sub_rev _ _).trans_le g) h).trans fit)⟩

end Front
end BGT.Gap.Power.Rotations
