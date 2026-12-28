/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadRealTest
public import PowerGap.GridJetPack

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {k L Q H : ℕ} {η ε δ : ℝ}

def MomentBounds (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (r : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
    |tau (P.starProjection * op (V^j))| ≤ δ j ∧
    |tau (J * P.starProjection * op (V^j))| ≤ δ j

omit [Nontrivial P] in
theorem pack_moments {V : Rot E} {δ : ℕ → ℝ} {j r : ℕ} (h : Shift P V η)
    (s : Preserves P J) (a : ScalarList J K) (b : MomentBounds P J V r δ)
    (jp : 0 < j) (jr : j < r) (ne : 2*j ≠ r) :
    |LinearMap.trace ℝ P (pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ j) ∧
    |LinearMap.trace ℝ P (pack P J * pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ j) := by
  rcases b j jp jr ne with ⟨p,q⟩
  constructor
  · have c : Preserves P 1 := fun _ => rfl
    have w := compressed_trace (δ := δ j) h c (fun _ => le_rfl) jr.le (by rw [one_mul]; exact p)
    rwa [pack_one,one_mul] at w
  · have g (x : E) : ‖J x‖ ≤ ‖x‖ := by
      rcases a with ⟨k,_⟩ | ⟨i,_⟩ | ⟨i,_⟩
      · rw [k,zero_apply,norm_zero]
        exact norm_nonneg _
      · exact (imaginary_orthogonal i x).1.le
      · exact (imaginary_orthogonal i x).1.le
    exact compressed_trace h s g jr.le q

def MixedNear (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (Q L m : ℕ)
    (η ε ρ δ : ℝ) : Prop :=
  ∃ r ∈ Finset.Icc 1 L, Q < r ∧ Shift P V η ∧ ScalarOn P J V r ε ∧
    ∃ D : Finset ℕ, D.card ≤ m ∧ (∀ j ∈ D, 0 < j ∧ j < r ∧ 2*j ≠ r) ∧
      MomentBounds P J V r (fun j => if j ∈ D then ρ else δ)

def priceAt (d L : ℕ) (η ε δ : ℝ) : ℝ :=
  2*(d*(L*η+δ)) + (d:ℝ)*(L*(L*η+ε))

structure PadCost (d k Q L H m : ℕ) (η ε ρ δ u : ℝ) : Prop where
  fit : ∀ N, d ≤ 4*N → N ≤ d → Inputs (N+N) k Q L H u ∧ k+1 ≤ N
  shift : 0 ≤ η
  scalar : 0 ≤ ε
  coarse : 0 ≤ ρ
  fine : 0 ≤ δ
  small : L*η+ε ≤ 1/4
  room : priceAt d L η ε δ + 2*L ≤ u
  mass : m * priceAt d L η ε ρ ≤ d/4

variable {u ρ : ℝ} {m d N r : ℕ}

theorem PadCost.focus (h : PadCost d k Q L H m η ε ρ δ u) (lo : d ≤ 4*N) (hi : N ≤ d)
    (lr : r ≤ L) (D : Finset ℕ) (ca : D.card ≤ m)
    (ok : ∀ j ∈ D, 0 < j ∧ j < r ∧ 2*j ≠ r) :
    Focus r N (fun j => 2*(d*(r*η+if j ∈ D then ρ else δ)) + (N:ℝ)*(j*(r*η+ε))) u := by
  have w := h.shift
  have s := h.scalar
  have a := h.coarse
  have b := h.fine
  refine ⟨D,priceAt d L η ε δ,ok,by unfold priceAt; positivity,
    le_trans (by gcongr) h.room,?_,?_⟩
  · apply le_trans (b := ∑ _j ∈ D, priceAt d L η ε ρ)
    · apply sum_le_sum
      intro j hj
      simp only [ite_eq_left hj,priceAt]
      have jl := (ok j hj).2.1.le.trans lr
      gcongr
    rw [sum_const,nsmul_eq_mul]
    have small : (d:ℝ)/4 ≤ N := by
      rw [div_le_iff₀ (by norm_num),mul_comm]
      exact_mod_cast lo
    exact le_trans (by have g : 0 ≤ priceAt d L η ε ρ := by unfold priceAt; positivity
                       gcongr) (h.mass.trans small)
  intro j _ jr _ ne
  simp only [ite_eq_right ne,priceAt]
  have jl := jr.le.trans lr
  gcongr

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
