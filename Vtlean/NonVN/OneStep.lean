import Vtlean.NonVN.Collision
import Vtlean.NonVN.Motion
import Vtlean.NonVN.Descent

/-!
# From separated evaluations to one reduction

The separated points and projection are supplied once and stay fixed
as W varies. The proof constructs all subgroup markings and the cover.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {k : ℕ} {C c V x W : ℝ} {S T X : Finset G}
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem square_length (W : ℝ) : exp (2*W) = exp W ^ 2 := by
  rw [two_mul, exp_add,pow_two]

/-- Numerical and analytic parts of the last step in the derived series.
The finite marking T consists of the short generators of the normal closure. -/
theorem last_motion (p : Compression G (E →L[ℝ] E)) (v : E) {j : Fin k}
    (h : Window C x V W k) (hs : ∀ t ∈ S, t⁻¹ ∈ S)
    (hd : ∀ t ∈ S, p.loss t ≤ lossBound (exp W) (scale x j) (factor x k))
    (hv : ∀ t ∈ S, p.orbitSize v t ≤ exp W)
    (hT : T ⊆ ball S (2*exp W + 2*(countStep V:ℝ))) (hstart : ∀ t ∈ T, p.move t ≤ 1/100) :
    ∀ t ∈ layer S T (countStep V) (depth x), ∀ z ∈ ball S (scale x j),
      dist (p.orbit v (t*z)) (p.orbit v z) ≤ motion (exp W) (factor x k) := by
  let δ := lossBound (exp W) (scale x j) (factor x k)
  let ν := noise (exp W) (countStep V) (scale x j) (factor x k)
  have hr := h.room j
  have hδ : 0 ≤ δ := mul_nonneg (exp_pos W).le hr.tiny.le
  have hν : 0 ≤ ν := hr.noise_pos
  have hcost := h.layer_cost
  rw [square_length] at hcost
  have hi := Nat.sub_le (depth x) 1
  have hw : 0 ≤ 2*exp W + 2*(countStep V:ℝ) := by positivity
  have hlen := layer_short hw hT hcost hi
  have hcomm : CommBound S (exp W ^ 2) (countStep V) ν p.move :=
    p.comm_bound hs hδ hd (sq_nonneg _) _
  have ht := layer_displacement hw hT hcost hν hr.noise_small hcomm hstart hi
  have ha : 0 ≤ displacementBudget ν (depth x-1) := by unfold displacementBudget; positivity
  intro t hmem z hz
  have he : (depth x - 1) + 1 = depth x := by unfold depth; omega
  rw [← he] at hmem
  obtain ⟨a,ha',b,hb,g,hg,rfl⟩ := layer_succ hmem
  exact (p.orbit_motion hs hδ hd (exp_pos W).le hv (sq_nonneg _) (Nat.cast_nonneg _)
    hr.ρ_pos.le (hlen ha') (hlen hb) hg hz ha (ht _ ha') (ht _ hb)).trans
      (hr.step_motion (h.decay j))

/-- A separated orbit at j and a small operator leakage bound imply the
entire local reduction for every admissible w, with the same j and D. -/
theorem one_step (p : Compression G (E →L[ℝ] E)) [FiniteDimensional ℝ p.space] (v : E)
    {j : Fin k} (h : Window C x V W k)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hvol : volume S (exp x) ≤ V)
    (hd : ∀ t ∈ S, p.loss t ≤ lossBound (exp W) (scale x j) (factor x k))
    (hv : ∀ t ∈ S, p.orbitSize v t ≤ exp W)
    (hX : X ⊆ ball S (scale x j / 2)) (hcard : exp (c*p.rank*x/k) ≤ (X.card : ℝ))
    (hsep : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      3*(scale x j / factor x k^3) < dist (p.orbit v z) (p.orbit v z')) :
    Nonempty (ReductionData S x C c j p.rank W) := by
  let δ := lossBound (exp W) (scale x j) (factor x k)
  let m := countStep V
  let P := p.periods S (exp W) δ
  let T := conjugates S P (m-1)
  let N := Subgroup.normalClosure (P : Set G)
  have hr := h.room j
  have hδ : 0 ≤ δ := mul_nonneg (exp_pos W).le hr.tiny.le
  obtain ⟨F,_,hcount,hcover⟩ := p.small_cover hs hδ hd (exp_pos W).le
  have hC : log 2001 ≤ C := by linarith [h.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2001)]
  have hP : P ⊆ ball S (2*exp W) := fun _ ht => (p.mem_periods.mp ht).1
  have hT : T ⊆ ball S (2*exp W+2*(m:ℝ)) := by
    apply (conjugates_length (by positivity) hP (m-1)).trans
    exact ball_mono (by linarith [show ((m-1:ℕ):ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1])
  have hgen : Subgroup.closure (T : Set G) = N :=
    milnor hS (by positivity) hP h.seed_cost (countStep_volume hvol)
  have hw : 0 ≤ 2*exp W + 2*(m:ℝ) := by positivity
  have hstart : ∀ t ∈ T, p.move t ≤ 1/100 := fun t ht =>
    (p.conjugate_periods (m:=m) hs hδ hd t ht).trans hr.start
  have hsym : ∀ t ∈ T, t⁻¹ ∈ T := conjugates_symm p.periods_symm S (m-1)
  have hl : ∀ i ≤ depth x, Subgroup.closure (layer S T m i : Set G) = derived N i ∧
      layer S T m i ⊆ ball S (exp (2*W)) := fun _ hi =>
    ⟨layer_generates hS hw hT hgen h.layer_cost h.milnor_cost (countStep_volume hvol) hi,
      layer_short hw hT h.layer_cost hi⟩
  refine reduction_of_motion N h.one Subgroup.subset_normalClosure hcover
    (Compression.cover_count hC hcount) (fun i hi => ⟨_,hl i hi.le⟩)
    (hl _ le_rfl).1 (layer_symm hsym _ _ _) (hl _ le_rfl).2
    (by unfold motion factor; positivity : 0 ≤ motion (exp W) (factor x k))
    (last_motion p v h hs hd hv hT hstart) hX hcard ?_
  intro z hz z' hz' hne
  exact (hr.separation (h.inner_le j)).trans_lt (hsep z hz z' hz' hne)

/-- The analytic input (packing of evaluation vectors), restricted to the
instances needed in the proof. An isometric action on a normed space
suffices. For a real Hilbert action with orthogonal projection, the loss
used here is the adjoint of the paper's loss at the inverse generator. -/
def EvaluationPacking (C c : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (x V : ℝ) (k : ℕ),
    Subgroup.closure (S : Set G) = ⊤ → (∀ g ∈ S, g⁻¹ ∈ S) → 1 ∉ S →
    0 < x → x ≤ V → volume S (exp x) ≤ V → (S.card : ℝ) ≤ 10*V →
    (¬ ∀ g, g ∈ ball S (exp (2/5*x))) →
    1 ≤ (k : ℝ) → log (C*(V/x)) ≤ k → (C*(2+V))^100 ≤ factor x k →
    ∃ (j : Fin k) (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (p : Compression G (E →L[ℝ] E)) (v : E) (X : Finset G),
      FiniteDimensional ℝ p.space ∧ 1 ≤ (p.rank : ℝ) ∧ (p.rank : ℝ) ≤ C*(V/x) ∧
      (∑ t ∈ S, (p.orbitSize v t)^2) ≤ S.card ∧
      (∀ t ∈ S, p.loss t ≤ C*√(S.card:ℝ)*(V/x)^2/(scale x j * factor x k^4)) ∧
      X ⊆ ball S (scale x j / 2) ∧ exp (c*p.rank*log (factor x k)) ≤ (X.card : ℝ) ∧
      ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
        3*(scale x j / factor x k^3) < dist (p.orbit v z) (p.orbit v z')

theorem word_reduction_of_packing (hC : 2001 ≤ C) (hp : EvaluationPacking.{u} C c) :
    WordReduction.{u} C (c/52) := by
  intro G _ S x V k hS hs hne hx hxV hvol hcard hfull hk hlog hwin
  have h : Window C x V (4*log (C*(2+V))) k := ⟨hC,hx,hxV,hk,le_rfl,hwin⟩
  obtain ⟨j,E,_,_,p,v,X,hfd,hr,hr',hen,hl,hX,hcount,hsep⟩ :=
    hp S x V k hS hs hne hx hxV hvol hcard hfull hk hlog h.factor_large
  refine ⟨j,p.rank,hr,hr',?_⟩
  intro W hlow hup
  have hw : Window C x V W k := ⟨hC,hx,hxV,hk,hlow,hup⟩
  have hL : √(S.card:ℝ) ≤ C*(2+V) := by
    have hv := hx.trans_le hxV
    have hu : (S.card:ℝ)+1 ≤ C*(2+V) := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) S.card]⟩ :
      √(S.card:ℝ) ≤ (S.card:ℝ)+1).trans hu
  refine one_step p v hw hS hs hvol (fun t ht => (hl t ht).trans
    (hw.loss j (sqrt_nonneg _) hL)) ?_ hX ?_ hsep
  · intro t ht
    have hu := Finset.single_le_sum (f := fun t => (p.orbitSize v t)^2)
      (fun t _ => sq_nonneg _) ht
    exact (Real.le_sqrt_of_sq_le (hu.trans hen)).trans (hL.trans hw.base_le)
  · unfold factor at hcount
    rw [Real.log_exp] at hcount
    exact le_trans (le_of_eq (congrArg Real.exp (by ring))) hcount

theorem nonVN_growth_of_packing_and_cyclic {C' : ℝ} (hC : 2001 ≤ C) (hc : 0 < c)
    (hp : EvaluationPacking.{u} C c) (hC' : 1 ≤ C') (hST : CyclicExtension.{u} C') :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((ball S R).card : ℝ) :=
  nonVN_growth_of_reduction_and_cyclic (by linarith) (div_pos hc (by norm_num))
    (word_reduction_of_packing hC hp) hC' hST

end Vtlean.NonVN
