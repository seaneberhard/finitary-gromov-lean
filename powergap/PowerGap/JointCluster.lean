/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WedgeBudget

/-! Select a large subfamily where neither of the two Gram entries is too small, measured from one common center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 25000000
variable {t d n r i j z : ℕ}

theorem score_net (s : Finset I) (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i) :
    ∃ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) ∧
      ∀ i ∈ s, ∃ j ∈ b, c ≤ H j i := by
  classical
  let sep := fun t : Finset I => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → H i j < c
  have ok : (s.powerset.filter sep).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [sep]⟩⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image _ Finset.card ok
  obtain ⟨ts,good⟩ := mem_filter.mp ht
  have subset := mem_powerset.mp ts
  refine ⟨t,subset,good,?_⟩
  intro i hi
  by_contra! far
  have miss : i ∉ t := fun mem => (self i hi).not_gt (far _ mem)
  have ht' : insert i t ∈ s.powerset.filter sep := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi subset),?_⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hjt <;> rcases mem_insert.mp hk with rfl|hkt
    · exact (ne rfl).elim
    · rw [sym]; exact far _ hkt
    · exact far _ hjt
    exact good _ hjt _ hkt ne
  have z := maximal _ ht'
  rw [card_insert_of_notMem miss] at z
  omega

variable [Finite I] {Z : Type} [NormedAddCommGroup Z]

theorem score_cluster (s : Finset I) (ne : s.Nonempty) (A : I → Z) (ρ : ℝ)
    (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i)
    (cost_bound : ∀ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) → b.card ≤ n) :
    ∃ r ⊆ s, ∃ j ∈ s, cost s A ρ ≤ n*cost r A ρ ∧ ∀ i ∈ r, c ≤ H j i := by
  classical
  obtain ⟨b,hb,e,v⟩ := score_net s H c sym self
  have ex (i : I) : ∃ j, i ∈ s → j ∈ b ∧ c ≤ H j i := by
    by_cases u : i ∈ s
    · obtain ⟨j,hj,w⟩ := v i u
      exact ⟨j,fun _ => ⟨hj,w⟩⟩
    exact ⟨i,fun z => (u z).elim⟩
  choose g hg using ex
  obtain ⟨l,injl⟩ := number_labels I
  obtain ⟨r,sub,⟨i,hi⟩,p,m⟩ := select_color (fun k => l (g k)) s A ρ ne
  have k : (s.image (fun k => l (g k))).card ≤ n := by
    refine (card_le_card (t := b.image l) ?_).trans
      (card_image_le.trans (cost_bound b hb e))
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hg z hz).1
  refine ⟨r,sub,g i,hb (hg i (sub hi)).1,p.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro j hj
  rw [injl (m i hi j hj)]
  exact (hg j (sub hj)).2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem joint_cluster (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : finrank ℝ E ≤ d*t^3000001) (rank : finrank ℝ F ≤ 2^(2*d))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 3000002)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1)
    (ne : s.Nonempty) (A : I → Z) (ρ : ℝ) :
    ∃ r ⊆ s, ∃ l ∈ s, cost s A ρ ≤ 2^(d*t^(j+4))*cost r A ρ ∧
      ∀ u ∈ r, invPower t (i+16)^(2*(d*t^j)) ≤
        (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j) := by
  let H := fun (l u : I) => (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j)
  let c := invPower t (i+16)^(2*(d*t^j))
  have h (l : I) (hl : l ∈ s) : H l l = 1 := by
    simp [H,p l hl,q l hl]
  refine score_cluster s ne A ρ H c (fun l u => by
    unfold H; rw [real_inner_comm (f l),real_inner_comm (g l)]) ?_ ?_
  · intro l hl
    rw [h l hl]
    exact pow_le_one₀ (invPower_pos big _).le ((invPower_tiny big (by omega)).trans (by norm_num))
  intro b sub e
  refine le_trans ?_ (wedge_cost big dp dim size rank (by omega : j ≤ 3000001))
  apply gram_count b H _ c (fun l hl => h l (sub hl))
    (fun l hl u hu neq => (e l hl u hu neq).le) _ (wedge_small big dp size rank hi hj room)
    (pow_nonneg (invPower_pos big _).le _)
  have g₀ := joint_gram_rank (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ F)
    f g (d*t^j) (256*t^j) (s := b) (fun l hl => p l (sub hl)) (fun l hl => q l (sub hl))
  simpa only [H,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] using g₀

theorem score_first {x y : ℝ} (kp : 0 < k)
    (q : |y| ≤ 1) (h : θ^(2*k) ≤ (x^2)^k*(y^2)^m) : θ ≤ |x| := by
  have v := h.trans (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _)
    (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q)))
  rw [← sq_abs x,← pow_mul] at v
  exact le_of_not_gt fun e => v.not_gt (pow_lt_pow_left₀ e (abs_nonneg _) (by positivity))

theorem score_second {x y : ℝ} (big : 6000001 ≤ t) (dp : 0 < d)
    (enough : 2*(i+16) ≤ 256*z) (q : |x| ≤ 1)
    (h : invPower t (i+16)^(2*(d*t^j)) ≤ (x^2)^(d*t^j)*(y^2)^(256*t^j)) :
    invPower t (z+1)^d < y^2 := by
  have e := (blade_gain big j d enough).trans (h.trans
    (mul_le_of_le_one_left (pow_nonneg (sq_nonneg _) _)
      (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q))))
  have c : invPower t (z+1) < invPower t z := by
    linarith only [invPower_gain big (by omega : z < z+1) (by norm_num : (2:ℝ) ≤ 6000001),
      invPower_pos big (z+1)]
  refine lt_of_lt_of_le (pow_lt_pow_left₀ c (invPower_pos big _).le dp.ne') ?_
  have tp : 0 < t := by omega
  exact le_of_not_gt fun f => e.not_gt (pow_lt_pow_left₀ f (sq_nonneg _) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations
