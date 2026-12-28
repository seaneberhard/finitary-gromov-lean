/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayered
public import PowerGap.FrontQuietAttach
public import PowerGap.FrontGateAttach

/-! A model may have a single factor below the dimension cutoff. -/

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

def LayerPanel (k : ℕ) (s : Finset I) (B : I → Rot E) (q z y p : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     (Fintype.card m.idx*z ≤ finrank ℝ E ∨ Fintype.card m.idx = 1) ∧
     Approx s B (fun i => m.act (f i)) Z δ ∧
     QuietPath s m f p (finrank ℝ E*y) k (Flag s m f q) (fun _ => True)

omit [FiniteDimensional ℝ E] in
theorem Layered.panel (v : Layered k s B q r y p δ) : LayerPanel k s B q r y p δ := by
  obtain ⟨m,X,f,k,e,g⟩ := v
  exact ⟨m,X,f,Or.inl k,e,g⟩

omit [FiniteDimensional ℝ E] in
theorem LayerPanel.layered (v : LayerPanel k s B q r y p δ) (d : r ≤ finrank ℝ E) :
    Layered k s B q r y p δ := by
  obtain ⟨m,X,f,k,e,g⟩ := v
  refine ⟨m,X,f,?_,e,g⟩
  rcases k with a|a
  · exact a
  rwa [a,one_mul]

theorem LayerPanel.single (big : 80000 ≤ p) (size : finrank ℝ E ≤ q) (pos : 0 ≤ δ) :
    LayerPanel k s B q r y p δ := by
  refine ⟨Model.single E,1,fun i _ => B i,Or.inr Fintype.card_unit,?_,?_⟩
  · intro i _
    change ‖op (B i)-op (1 * B i)‖ ≤ _
    rwa [one_mul,sub_self,norm_zero]
  apply Capped.path
  exact Capped.all big (fun _ => Or.inl size)

theorem Layered.attach [DecidableEq (Rot E)] {a z : ℕ}
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (u : Follows s B Z P D δ) (v : Follows s B Z Pᗮ T δ)
    (pos : 0 ≤ δ) (pos' : 0 ≤ η) (fit : 2*δ+η ≤ ρ)
    (cheap : LayerPanel k s T q z y p η)
    (num : a+a ≤ finrank ℝ E)
    (allow : 2*a ≤ z)
    (poor : ¬ RichCorner s B P p (finrank ℝ E*y)) :
    Layered (k+1) s B q a y p ρ := by
  obtain ⟨m,H,f,k,w,c⟩ := cheap
  let g := joined D m f
  have e : Approx s B (fun i => ((Model.single P).combine m).act (g i)) (Z*pair P 1 H) ρ := by
    intro i hi
    exact (join_price u v pos hi (show ‖op (D i) - op (1 * D i)‖ ≤ η by
      rwa [one_mul,sub_self,norm_zero]) (w _ hi)).trans fit
  refine ⟨_,_,g,?_,e,QuietPath.add_corner (c.relax Subset.rfl (fun _ h => h) (Nat.mul_le_mul_right y
    (show finrank ℝ Pᗮ ≤ finrank ℝ E by have := P.finrank_add_finrank_orthogonal; omega)))
      big tiny e poor⟩
  change Fintype.card (Unit ⊕ m.idx) * a ≤ _
  rw [Fintype.card_sum,Fintype.card_unit,add_mul,one_mul]
  rcases k with u | w
  · have le := (Nat.mul_le_mul_left (Fintype.card m.idx) allow).trans u
    rw [mul_left_comm] at le
    have := P.finrank_add_finrank_orthogonal
    omega
  · rwa [w,one_mul]

end Front
end BGT.Gap.Power.Rotations
