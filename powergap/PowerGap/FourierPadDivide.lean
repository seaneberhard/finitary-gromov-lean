/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadCycle

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000

variable {V : Rot E} {B : ℕ} {ρ : ℝ}

/-- In addition to a bound on all the traces before the first return,
use a stronger one on powers of sufficiently high order. -/
structure CyclicData (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E)
    (L B : ℕ) (η ε ρ δ : ℝ) : Prop where
  main : Coherent P J V L η ε ρ
  sharp : ∀ i ≤ L*B, 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2
  far : ∀ j ≤ L, (∀ i, 0 < i → i ≤ B → bias J ((V^j)^i) ≤ 1/100) →
    |tau (P.starProjection * op (V^j))| ≤ δ ∧
    |tau (J * P.starProjection * op (V^j))| ≤ δ

omit [Nontrivial P] in
theorem cyclic_return (s : ScalarList J K) (base : divisorBase ≤ t)
    (u : CyclicData P J V (t^580000) (t^282223) η ε (invPower t 284000) (invPower t 357000))
    (hit : Resonance J (t^580000) V) :
    Resonance J (t^177500) V ∨
    Near P J V (t^177500) (t^355000) η ε (invPower t 180000) ∨
    MixedNear P J V (t^355000) (t^580000) (t^283000) η ε (invPower t 284000) (invPower t 357000) := by
  have big := divisorBase_start.trans base
  have tp : 0 < t := by omega
  let ix := (Icc 1 (t^580000)).filter (fun i => 1/100 < bias J (V^i))
  have ne : ix.Nonempty := by
    obtain ⟨j,hj,g⟩ := hit
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := ix.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ ix from min'_mem ix ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  by_cases low : r ≤ t^177500
  · exact Or.inl ⟨r,mem_Icc.mpr ⟨rp,low⟩,h⟩
  have early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100 := by
    intro j jp jr
    exact le_of_not_gt fun g => jr.not_ge (min'_le ix j (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))
  have co := half_order s u.main rq h early
  right
  by_cases mid : r ≤ t^355000
  · have v : invPower t 284000 ≤ invPower t 180000 := by
      apply (inv_le_inv₀ (power_pos big _) (power_pos big _)).mpr
      unfold power
      exact_mod_cast Nat.pow_le_pow_right tp (by decide : 180000 ≤ 284000)
    left
    refine ⟨r,mem_Icc.mpr ⟨rp,mid⟩,lt_of_not_ge low,u.main.moves,u.main.scalar r rq h,?_⟩
    intro j jp jr e
    exact ⟨(co j jp jr e).1.trans v,(co j jp jr e).2.trans v⟩
  right
  obtain ⟨D,size,ok,clean⟩ := few_frequencies base rp rq
  refine ⟨r,hr,lt_of_not_ge mid,u.main.moves,u.main.scalar r rq h,D,size,ok,?_⟩
  intro j jp jr e
  by_cases mem : j ∈ D
  · simpa only [ite_eq_left mem] using co j jp jr e
  simp only [ite_eq_right mem]
  apply u.far j (jr.le.trans rq)
  intro i ip ib
  rw [←pow_mul]
  apply le_of_not_gt
  intro bad
  have rb := rq.trans (Nat.le_mul_of_pos_right _ (pow_pos tp 282223))
  exact clean j jp jr e mem i ip ib
    (return_divides s rp rb h early u.sharp _ (Nat.mul_le_mul (jr.le.trans rq) ib) bad)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
