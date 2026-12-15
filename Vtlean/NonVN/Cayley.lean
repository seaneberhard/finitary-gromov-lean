import Vtlean.NonVN.GoodTime
import Vtlean.NonVN.WordBall
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Vtlean.CarneVaropoulosProof

/-!
# The saved vtlean walk on the actual Cayley graph

The graph metric here counts products on the right. The comparison
with the padded finite word ball is exact, also for real radii.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- The reduction always supplies a marking of this form. -/
structure Marking (S : Finset G) : Prop where
  gen : Subgroup.closure (S : Set G) = ⊤
  symm : ∀ s ∈ S, s⁻¹ ∈ S
  no_one : 1 ∉ S
  ne : S.Nonempty

namespace Marking
variable {S : Finset G} (h : Marking S)

theorem of_not_full {R : ℝ} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hs : ∀ s ∈ S, s⁻¹ ∈ S) (he : 1 ∉ S) (hn : ¬ ∀ x, x ∈ ball S R) : Marking S := by
  refine ⟨hS,hs,he,?_⟩
  by_contra hne
  apply hn
  intro x
  have hx : x ∈ Subgroup.closure (S : Set G) := hS.symm ▸ Subgroup.mem_top _
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.coe_empty,
    Subgroup.closure_empty,Subgroup.mem_bot] at hx
  rw [hx]
  exact one_ball _ _

abbrev cayley (S : Finset G) := SimpleGraph.mulCayley (S : Set G)

def neighbors (S : Finset G) (x : G) : Finset G := by
  classical
  exact S.image (x * ·)

theorem neighbors_card (S : Finset G) (x : G) : (neighbors S x).card = S.card := by
  classical
  exact Finset.card_image_of_injective _ (mul_right_injective x)

include h

theorem adj (x y : G) : (cayley S).Adj x y ↔ x⁻¹*y ∈ S := by
  rw [cayley,SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_,ha|hb⟩
    · exact ha
    · simpa using h.symm _ hb
  · intro hu
    exact ⟨fun he => h.no_one (by simpa [he] using hu),.inl hu⟩

theorem neighbors_eq (x : G) : (cayley S).neighborSet x = (neighbors S x : Set G) := by
  classical
  ext y
  change (cayley S).Adj x y ↔ y ∈ neighbors S x
  rw [h.adj,neighbors,Finset.mem_image]
  exact ⟨fun hy => ⟨_,hy,mul_inv_cancel_left x y⟩,by rintro ⟨s,hs,rfl⟩; simpa using hs⟩

theorem edge (x : G) {t : G} (ht : t ∈ S) : (cayley S).Adj x (x*t) := by
  rw [h.adj,inv_mul_cancel_left]
  exact ht

theorem connected : (cayley S).Connected := by
  constructor
  intro x y
  suffices ∀ t ∈ Subgroup.closure (S : Set G), (cayley S).Reachable x (x*t) by
    simpa using this (x⁻¹*y) (by rw [h.gen]; trivial)
  intro t ht
  induction ht using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right t _ g hg ih => rw [← mul_assoc]; exact ih.trans (h.edge _ hg).reachable
  | mul_inv_cancel t _ g hg ih =>
    rw [← mul_assoc]
    exact ih.trans (h.edge _ (h.symm _ hg)).reachable

theorem word_length (x : G) (w : List G) (hw : ∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) :
    (cayley S).dist x (x*w.prod) ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun ht => inv_inv t ▸ h.symm _ ht)
    rw [List.prod_cons,←mul_assoc,List.length_cons]
    apply ((h.edge x ht).reachable.dist_triangle_left _).trans
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (h.edge x ht),add_comm]
    exact Nat.succ_le_succ (ih _ hw.2)

theorem walk_word {x y : G} (p : (cayley S).Walk x y) :
    x⁻¹*y ∈ ball S (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z ha p ih =>
    have hz := mem_ball_mul zero_le_one (Nat.cast_nonneg p.length)
      (subset_ball (S:=S) le_rfl ((h.adj _ _).mp ha)) ih
    rw [mul_assoc,mul_inv_cancel_left,add_comm,←Nat.cast_succ] at hz
    exact hz

theorem distance_iff (x y : G) {R : ℝ} (hR : 0 ≤ R) :
    ((cayley S).dist x y : ℝ) ≤ R ↔ x⁻¹*y ∈ ball S R := by
  constructor
  · intro hd
    obtain ⟨p,hp⟩ := h.connected.exists_walk_length_eq_dist x y
    exact ball_mono (by rwa [hp] : (p.length:ℝ) ≤ R) (h.walk_word p)
  · intro hy
    obtain ⟨w,hw,hl,he⟩ := (mem_ball_iff hR).mp hy
    have hu := h.word_length x w hw
    rw [he,mul_inv_cancel_left] at hu
    exact (Nat.cast_le.mpr hu).trans hl

omit h in
def weight (S : Finset G) (x y : G) : ℝ := by
  classical
  exact if (cayley S).Adj x y then (S.card : ℝ)⁻¹ else 0

omit h in
theorem weight_adj {x y : G} (ha : (cayley S).Adj x y) :
    weight S x y = (S.card : ℝ)⁻¹ := by simp [weight,ha]

omit h in
theorem weight_other {x y : G} (ha : ¬(cayley S).Adj x y) :
    weight S x y = 0 := by simp [weight,ha]

omit h in
theorem weight_congr {x y z t : G} (he : (cayley S).Adj x y ↔ (cayley S).Adj z t) :
    weight S x y = weight S z t := by
  by_cases hh : (cayley S).Adj x y
  · rw [weight_adj hh,weight_adj (he.mp hh)]
  · rw [weight_other hh,weight_other (mt he.mpr hh)]

theorem card_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.ne)

theorem weight_sum (x : G) : ∑ᶠ y, weight S x y = 1 := by
  have hs : Function.support (weight S x) ⊆ (neighbors S x : Set G) := by
    rw [←h.neighbors_eq]
    intro y hy
    by_contra hn
    exact hy (weight_other hn)
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hu : ∀ y ∈ neighbors S x, weight S x y = (S.card : ℝ)⁻¹ := by
    intro y hy
    exact weight_adj (show y ∈ (cayley S).neighborSet x by rw [h.neighbors_eq]; exact hy)
  rw [Finset.sum_congr rfl hu, Finset.sum_const, nsmul_eq_mul,neighbors_card,mul_inv_cancel₀ h.card_pos.ne']

def graph : Vtlean.VTGraph.{u,u} G where
  toSimpleGraph := cayley S
  connected := h.connected
  neighborSet_finite x := by rw [h.neighbors_eq]; exact Finset.finite_toSet _
  degree := S.card
  regular x := by rw [h.neighbors_eq,Set.ncard_coe_finset,neighbors_card]
  ν := weight S
  ν_symm x y := weight_congr ((cayley S).adj_comm x y)
  ν_pos_of_adj := fun _ _ ha => (weight_adj ha).symm ▸ inv_pos.mpr h.card_pos
  ν_eq_zero_of_not_adj := fun _ _ hn => weight_other hn
  ν_sum_one := h.weight_sum
  Grp := G
  grp_group := inferInstance
  grp_action := inferInstance
  adj_smul := fun _ _ _ => SimpleGraph.mulCayley_adj_mul_iff_right
  weight_smul g x y := by
    change weight S (g*x) (g*y) = _
    have he : (cayley S).Adj (g*x) (g*y) ↔ (cayley S).Adj x y :=
      SimpleGraph.mulCayley_adj_mul_iff_right
    exact weight_congr he
  pretransitive := by infer_instance

theorem graph_ball {R : ℝ} (hR : 0 ≤ R) :
    h.graph.ball 1 ⌊R⌋₊ = (ball S R : Set G) := by
  ext y
  change (cayley S).dist 1 y ≤ ⌊R⌋₊ ↔ y ∈ ball S R
  rw [Nat.le_floor_iff hR, h.distance_iff 1 y hR,inv_one,one_mul]

theorem graph_volume {R : ℝ} (hR : 0 ≤ R) : h.graph.b 1 ⌊R⌋₊ = (ball S R).card := by
  rw [VTGraph.b,h.graph_ball hR,Set.ncard_coe_finset]

theorem carne {n : ℕ} (hn : 1 ≤ n) {x : G} {R : ℝ} (hR : 0 ≤ R) (hx : x ∉ ball S R) :
    (h.graph.walkPMF n 1 x).toReal ≤ 2*exp (-(R^2)/(2*n)) := by
  have hu : R < ((cayley S).dist 1 x : ℝ) := by
    rw [←not_le,h.distance_iff 1 x hR,inv_one,one_mul]
    exact hx
  let : MeasurableSpace G := ⊤
  let : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  apply (h.graph.hasCarneVaropoulosBound n hn 1 x).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hR hu.le 2)) (by positivity)))
    (by norm_num)

theorem cayley_good_time [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {x d : ℝ} (hx : 40 ≤ x) (hd : 1 ≤ d) (hb : log ((ball S (exp x)).card:ℝ) ≤ d*x) :
    ∃ k : ℕ, exp (3/5*x) < (k:ℝ)+1 ∧ (k:ℝ)+1 ≤ exp (13/20*x) ∧
      ((k:ℝ)+1)*h.graph.incrementalEntropy k 1 ≤ 40*d :=
  graph_good_time h.graph 1 hx hd (by rwa [h.graph_volume (exp_pos _).le])

theorem step_uniform (x : G) {s : G} (hs : s ∈ S) :
    (h.graph.stepPMF x (x*s)).toReal = (S.card : ℝ)⁻¹ := by
  change (ENNReal.ofReal (weight S x (x*s))).toReal = _
  rw [weight_adj (h.edge x hs),ENNReal.toReal_ofReal (by positivity)]

open scoped Classical in
theorem tail {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (B : Finset G) :
    ∑ x ∈ B, (if x ∈ ball S R then 0 else (h.graph.walkPMF n 1 x).toReal) ≤
      B.card * (2*exp (-(R^2)/(2*n))) := by
  classical
  rw [←nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · positivity
  · exact h.carne hn hR ‹_›

end Marking

end Vtlean.NonVN
