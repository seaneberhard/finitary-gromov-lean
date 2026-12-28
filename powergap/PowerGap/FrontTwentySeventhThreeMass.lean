/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTileBound

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The complementary purity is controlled by the norm of scalar combinations of those same rows. -/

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

omit [Fintype D₀] [Fintype A₀] [Fintype B₀] in
theorem reverse_frame (fit : Cooperates o e) :
    Cooperates oᶜ (e.trans (Equiv.prodComm _ _)) := by
  intro x y
  change exchange oᶜ x y = e.symm ((e x).1,(e y).2)
  rw [← fit y x]
  funext i
  by_cases h : i ∈ o <;> simp [exchange,h]

theorem scalar_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ f : A₀ → ℝ, ∑ j, ‖∑ i, f i • g i j‖^2 ≤ a*∑ i, f i^2) :
    purity (splitSet oᶜ D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun B₀ ℝ
  apply tile_bound (reverse_frame fit) b p
  apply FrameBound.of_sum p
  intro f
  rw [pair_norm b]
  have m (i j) : mat (tile (e.trans (Equiv.prodComm _ _)) b u i) (b j) = g i j := by
    rw [tile,pack_at]
    change u (e.symm (i,j)) = g i j
    rw [eq,Equiv.apply_symm_apply]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,m]
  exact test f

end

/-! Coordinates for three input slots in the sampling test. -/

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

structure ThreeIndex (i j k : Ω) : Prop where
  ab : i ≠ j
  ac : i ≠ k
  bc : j ≠ k
  all : ∀ l : Ω, l = i ∨ l = j ∨ l = k

variable {i₀ j₀ k₀ : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.swap (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex j₀ i₀ k₀ :=
  ⟨Ne.symm w.ab,w.bc,w.ac,fun l => by have := w.all l;tauto⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.last (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex k₀ i₀ j₀ :=
  ⟨Ne.symm w.ac,Ne.symm w.bc,w.ab,fun l => by have := w.all l;tauto⟩

def ThreeIndex.coords (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    (Ω → D₀) ≃ D₀ × D₀ × D₀ where
  toFun x := (x i₀,x j₀,x k₀)
  invFun v l := if l = i₀ then v.1 else if l = j₀ then v.2.1 else v.2.2
  left_inv x := by
    funext l
    rcases w.all l with h|h|h <;> rw [h] <;>
      simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]
  right_inv v := by simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]

omit [Fintype Ω] [Fintype D₀] in
theorem ThreeIndex.coop (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    Cooperates {i₀} (w.coords D₀) := by
  intro x y
  apply (w.coords D₀).injective
  rw [Equiv.apply_symm_apply]
  change (exchange {i₀} x y i₀,exchange {i₀} x y j₀,exchange {i₀} x y k₀) =
    (y i₀,x j₀,x k₀)
  simp [exchange,Ne.symm w.ab,Ne.symm w.ac]

end

/-! A vector and scalar estimate for each slot suffice for every proper cut. -/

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

def BothCuts (u : (Ω → D₀) → E) (i : Ω) (a : ℝ) :=
  ∀ o : Finset Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ →
    purity (splitSet o D₀) u ≤ a*∑ x, ‖u x‖^2

theorem ThreeIndex.bounds (w : ThreeIndex i₀ j₀ k₀) (p : 0 ≤ a)
    (h : D₀ → D₀ → D₀ → E)
    (eq : ∀ x, u x = h (x i₀) (x j₀) (x k₀))
    (test : ∀ v : D₀ → E, ∑ j, ∑ k, (∑ i, ⟪h i j k,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2)
    (dual : ∀ g : D₀ → ℝ, ∑ j, ∑ k, ‖∑ i, g i • h i j k‖^2 ≤ a*∑ i, g i^2) :
    BothCuts u i₀ a := by
  let f := fun i (v : D₀×D₀) => h i v.1 v.2
  rintro o (rfl|rfl)
  · apply vector_cut (g:=f) (w.coop D₀) p eq
    intro v
    rw [Fintype.sum_prod_type]
    exact test v
  apply scalar_cut (g:=f) (w.coop D₀) p eq
  intro g
  rw [Fintype.sum_prod_type]
  exact dual g

end

/-! All six proper cuts of the four-slot tensor, in the slot order used by the sign test. -/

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

omit [Fintype D₀] in
theorem ThreeIndex.index (w : ThreeIndex i₀ j₀ k₀) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    ∃ i : Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ := by
  rcases h with h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact ⟨i,.inl hi⟩
  have e : (univ : Finset Ω) = {i₀,j₀,k₀} := by
    ext l
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using w.all l
  have a : Fintype.card Ω = 3 := by
    rw [← card_univ,e]
    simp [w.ab,w.ac,w.bc]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show oᶜ.card = 1 by rw [card_compl,a,h])
  exact ⟨i,.inr (by rw [← hi,compl_compl])⟩

theorem TripleFlat.cuts (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    purity (splitSet o D₀) u ≤ a^2 * ∑ x, ‖u x‖^2 := by
  obtain ⟨i,m⟩ := w.index o h
  rcases w.all i with rfl|rfl|rfl
  · exact w.bounds (sq_nonneg _) (doubleRow b₀ z) eq
      (t.direct b₀) (t.first_vector b₀) o m
  · exact w.swap.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j i k) eq
      (t.middle b₀) (t.middle_vector b₀) o m
  exact w.last.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j k i) eq
    (t.last b₀) (t.last_vector b₀) o m

end

/-! The contraction preserves a quantitative amount of mass and has a bounded output covariance. -/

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

theorem ThreeIndex.sum (w : ThreeIndex i₀ j₀ k₀)
    (g : D₀ → D₀ → D₀ → ℝ) :
    (∑ x : Ω → D₀, g (x i₀) (x j₀) (x k₀)) = ∑ i, ∑ j, ∑ k, g i j k := by
  have a := (w.coords D₀).sum_comp (fun y => g y.1 y.2.1 y.2.2)
  simp only [Fintype.sum_prod_type] at a
  exact a

theorem ThreeIndex.energy (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    ∑ x, ‖u x‖^2 = ‖raw z‖^2 := by
  simp only [eq]
  exact (w.sum (fun i j k => ‖doubleRow b₀ z i j k‖^2)).trans (double_mass b₀ z)

theorem TripleFlat.first_bound (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    FrameBound u (a^2) := by
  intro y
  simp only [eq]
  exact (w.sum (fun i j k => ⟪doubleRow b₀ z i j k,y⟫^2)).le.trans (t.output b₀ y)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
