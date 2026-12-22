/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalArcRep
public import PowerGap.IntervalBulkCycle
public import PowerGap.IntervalDiscReturnStart
public import PowerGap.IntervalLocalChunkCell
public import PowerGap.IntervalLocalLadder
public import PowerGap.IntervalLocalProbes
public import PowerGap.IntervalSparseProjection
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking

/-! Large sets with small hereditary averages cannot centralize one another even approximately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable [Nontrivial E] {m : ℕ} {s a : Finset (Rot E)}

theorem SmallAverages.rows (h : SmallAverages m s point)
    (size : 2^(7*r)*m < s.card) :
    ∃ (u : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E),
      (∀ i, u i ∈ s) ∧ OrthogonalRows u w := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have cut (k : ℕ) (p : k ≤ r+1) : 2^(7*k)*m < s.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 7 p))) size
    obtain ⟨u,w,us,wh⟩ := ih (cut r (Nat.le_succ _))
    let P := Submodule.span ℝ (Set.range w)
    have dim : finrank ℝ P ≤ r := (finrank_range_le_card w).trans_eq (Fintype.card_fin _)
    obtain ⟨U,hU,p⟩ := h.project (fun i _ => (point_unit i).le) P
      (cut _ (dim.trans (Nat.le_succ _)))
    let z := Pᗮ.starProjection (point U)
    have zp : z ∈ Pᗮ := (Pᗮ.orthogonalProjectionOnto (point U)).prop
    have zl : ‖z‖ ≤ 1 := (Pᗮ.starProjection.le_opNorm (point U)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans_eq (point_unit U))
    have zc : ‖point U-z‖ ≤ 1/5 := by
      unfold z
      rw [starProjection_orthogonal_val,sub_sub_cancel]
      exact p
    have wo (i : Fin r) : ⟪w i,z⟫ = 0 :=
      (mem_orthogonal _ _).mp zp _ (subset_span ⟨i,rfl⟩)
    refine ⟨Fin.cons U u,Fin.cons z w,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hU
      | succ i => simpa only [Fin.cons_succ] using us i
    · intro i
      cases i using Fin.cases with
      | zero => exact zl
      | succ i => simpa only [Fin.cons_succ] using wh.unit i
    · intro i
      cases i using Fin.cases with
      | zero => exact zc
      | succ i => simpa only [Fin.cons_succ] using wh.close i
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [Fin.cons_zero,Fin.cons_succ]; exact (real_inner_comm (w j) z).trans (wo j)
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [Fin.cons_zero,Fin.cons_succ,wo]
        | succ j => rw [Fin.cons_succ,Fin.cons_succ,wh.perp i j (fun e => ne (congrArg Fin.succ e))]

theorem SmallAverages.conflict (h : SmallAverages m s point) (k : SmallAverages m a point)
    (hs : 2^(112*finrank ℝ E)*m < s.card) (ha : 2^(112*finrank ℝ E)*m < a.card)
    (comm : ∀ U ∈ s, ∀ V ∈ a, ce U V ≤ 1) : False := by
  rw [show 112*finrank ℝ E = 7*(16*finrank ℝ E) by ring] at hs ha
  obtain ⟨u,w,us,wh⟩ := h.rows hs
  obtain ⟨v,z,va,zh⟩ := k.rows ha
  refine wh.not_commuting zh ?_ (fun i j => comm _ (us i) _ (va j))
  have e : 10 * dR E < 16 * dR E := by linarith [dR_pos (E := E)]
  push_cast
  exact e

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A scalar record bounds the exceptional entries in every row. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {a h : ℕ}
omit [DecidableEq (Rot E)]
theorem low_row_mean [Nontrivial E] (X : Rot E)
    (s : Finset (Rot E))
    (few : (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ∑ Y ∈ s, ⟪point X,point Y⟫ ≤ (s.card:ℝ)*(1/50) + h := by
  have z (Y : Rot E) (_ : Y ∈ s) :
      ⟪point X,point Y⟫ ≤ 1/50 + if 1/50 < ⟪point X,point Y⟫ then (1:ℝ) else 0 := by
    split
    · have b := real_inner_le_norm (point X) (point Y)
      rw [point_unit,point_unit] at b
      linarith
    · linarith
  refine (sum_le_sum z).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (Nat.cast_le.mpr few)

theorem mean_by_rows [Nontrivial E]
    (s : Finset (Rot E)) (many : 200*h ≤ s.card)
    (few : ∀ X ∈ s, (s.filter fun Y => 1/50 < ⟪point X,point Y⟫).card ≤ h) :
    ‖∑ X ∈ s, point X‖ ≤ (s.card:ℝ)/6 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  have g := sum_le_sum (s := s) fun X x => low_row_mean X s (few X x)
  rw [sum_const,nsmul_eq_mul] at g
  have h₁ : (200:ℝ)*h ≤ s.card := by exact_mod_cast many
  exact g.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg s.card)])

variable {P : Submodule ℝ E} {X₀ Y₀ : Rot P} {J : E →L[ℝ] E}

theorem high_lift [Nontrivial E] [Nontrivial P]
    (f : Shadows P.subtypeₗᵢ U X₀ σ) (g : Shadows P.subtypeₗᵢ V Y₀ σ)
    (nn : 0 ≤ σ) (sm : σ ≤ 1/1000) (dim : 500*dR Pᗮ ≤ dR P)
    (q : 1/50 < ⟪point X₀,point Y₀⟫) : 1/100 < bias J (U⁻¹*V) := by
  have r : Shadows P.subtypeₗᵢ (U⁻¹*V) (X₀⁻¹*Y₀) (σ+σ) := f.symm.mul g
  have v := (abs_le.mp (shadows_trace r (by positivity))).1
  have d : dR P + dR Pᗮ = dR E := by
    unfold dR
    exact_mod_cast P.finrank_add_finrank_orthogonal
  rw [point,point,frame_pair,tau_eq,lt_inv_mul_iff₀ dR_pos] at q
  apply lt_of_lt_of_le _ (real_le_bias _ _)
  rw [tau_eq,lt_inv_mul_iff₀ dR_pos]
  linarith only [q,d,dim,v,mul_le_mul_of_nonneg_left sm (dR_nonneg P),dR_nonneg P]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Word counts and energy margins for the two families of tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem probe_many_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (k : ℕ) :
    4*a^2 < (↑(n^(2*k+10):ℕ):ℝ)*(invPower n k)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  change 4*a^2 < power n (2*k+10)*(invPower n k)^2
  rw [invPower_pow,invPower,← div_eq_mul_inv,lt_div_iff₀ (power_pos big _),mul_assoc]
  have h := mul_le_mul_of_nonneg_right x (power_pos big (k*2)).le
  rw [power_mul] at h
  linarith only [h,power_gain big (by omega : 2+k*2 < 2*k+10)
    (by norm_num : (5:ℝ) ≤ 6000001),power_pos big (2+k*2)]

theorem probe_energy_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) :
    (3/4:ℝ)^j*(a^2*2^2) +
      a^2*((↑(n^2010:ℕ):ℝ)*invPower n 3060+j*invPower n 3060)^2 ≤ (invPower n 990)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  have y : (j:ℝ) ≤ power n 2010 := by
    have f : (n:ℝ) = power n 1 := by simp [power]
    exact (Nat.cast_le.mpr low).trans (f.le.trans (power_mono big (by decide : 1 ≤ 2010)))
  have z := (mul_le_mul_of_nonneg_right y (invPower_pos big 3060).le)
  have p : power n 2010*invPower n 3060+j*invPower n 3060 ≤ invPower n 1040 := by
    linarith only [z,power_inv_gain big (by decide : 2010+1040 < 3060)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have v := mul_le_mul gain (mul_le_mul_of_nonneg_right x (sq_nonneg (2:ℝ)))
    (by positivity) (invPower_pos big _).le
  have hn := invPower_pos big 3060
  have hn₁ := power_pos big 2010
  have w := mul_le_mul x (pow_le_pow_left₀ (by positivity) p 2)
    (sq_nonneg _) (power_pos big _).le
  rw [invPower_pow] at w ⊢
  change (3/4:ℝ)^j*(a^2*2^2)+a^2*(power n 2010*invPower n 3060+j*invPower n 3060)^2 ≤ _
  linarith only [v,w,power_inv_gain big (by decide : 2+990*2 < 2020)
    (by norm_num : (8:ℝ) ≤ 6000001),power_inv_gain big (by decide : 2+990*2 < 1040*2)
    (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! One list of tests with either of the two output accuracies required by the descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
set_option exponentiation.threshold 25000000
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem probe_error_price (big : 6000001 ≤ n) (d : a ≤ n) (low : j ≤ n)
    (hi : k+4 ≤ 990) :
    (2*invPower n 990+invPower n 1000+2*j*invPower n (k+4))*√a ≤ invPower n k := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  have a₁ : (j:ℝ) ≤ power n 1 := e ▸ (Nat.cast_le.mpr low)
  have a₂ : √a ≤ power n 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨(power_pos big _).le,d.trans (e.trans_le
      (le_self_pow₀ (power_one big _) (by decide)))⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right a₂ (by
    have := invPower_pos big 990
    have := invPower_pos big 1000
    have := invPower_pos big (k+4)
    positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (power_pos big 1).le)
    (power_inv_bound big (by omega : 1+k ≤ k+1))
  have z := mul_le_mul_of_nonneg_right a₁ (invPower_pos big (k+4)).le
  linarith only [z,invPower_gain big (by omega : k+1 < 990) (by norm_num : (6:ℝ) ≤ 6000001),
      invPower_gain big (by omega : k+1 < 1000) (by norm_num : (3:ℝ) ≤ 6000001),
      power_inv_gain big (by omega : 1+(k+1) < k+4) (by norm_num : (6:ℝ) ≤ 6000001)]

theorem probe_cost_scale [Nontrivial E]
    (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) (hi : k+4 ≤ 990) :
    ProbeCost E ((n^6130)^j) j (invPower n (k+4)) (invPower n k) := by
  intro D one
  have d : (finrank ℝ E:ℝ) ≤ n := Nat.cast_le.mpr dim
  have nn : 0 ≤ (finrank ℝ E:ℝ) := by positivity
  obtain ⟨s,sub,c,h⟩ := probe_conjugacy (j := j) one (invPower_pos big 3060).le
    (one_le_pow₀ (by omega : 1 ≤ n)) (probe_many_power big d nn 3060)
    (invPower_pos big 1000).le (probe_many_power big d nn 1000)
    (invPower_pos big 990).le (probe_energy_power big d nn low gain)
  refine ⟨s,sub,c,fun U u W w => ?_⟩
  rw [ce.op_eq]
  exact (h U _ (invPower_pos big (k+4)).le (fun V v =>
    (ce.op_eq V U).symm.trans_le (u V v)) W w).trans (probe_error_price big d low hi)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Many separated commutators with one test word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem commutator_cut (ne : S.Nonempty) (small : η+η ≤ ε)
    (cov : ∀ Y ∈ S, ∃ Z ∈ T, ud ⁅Y,W⁆ Z ≤ η) (size : T.card ≤ N) :
    ∃ b, Shrink S b N ∧ Tight b (fun Y => ⁅Y,W⁆) ε := by
  obtain ⟨b,h,Z,_,a⟩ := large_record (p := fun Y Z => ud ⁅Y,W⁆ Z ≤ η) ne cov
  refine ⟨b,⟨h.1,h.2.1,h.2.2.trans (Nat.mul_le_mul_right _ size)⟩,?_⟩
  intro i hi k hk
  exact (ud.tri _ Z _).trans ((add_le_add (a _ hi)
    ((ud.symm Z ⁅k,W⁆).le.trans (a _ hk))).trans small)

omit [FiniteDimensional ℝ E] in
theorem ProbeCost.commutes (pr : ProbeCost E p j ε δ)
    (sv : B.Nonempty) (pos : 0 ≤ η) (small : η+η ≤ ε) (high : 0 < N)
    (few : ∀ W ∈ (insert 1 A)^p, ∀ T ⊆ B.image (fun Y => ⁅Y,W⁆),
      UDSeparated T η → T.card ≤ N) :
    ∃ b, Shrink B b (N^j) ∧ ∀ i ∈ b, ∀ k ∈ b, ∀ W ∈ A, ce W (i⁻¹*k) ≤ δ := by
  have cut (W) (w : W ∈ (insert 1 A)^p) (v) (s : v ⊆ B) (e : v.Nonempty) :
      ∃ b, Shrink v b N ∧ Tight b (fun Y => ⁅Y,W⁆) ε := by
    obtain ⟨T,h,a,c⟩ := ud.net (B.image (fun Y => ⁅Y,W⁆)) pos
    exact commutator_cut e small (fun _ i => c _ (mem_image_of_mem _ (s i))) (few _ w _ h a)
  obtain ⟨b,q,t⟩ := pr.shrink (R := id) (mem_insert_self 1 A) sv cut high
  exact ⟨b,q,fun _ i _ k _ w => t _ i _ k _ (mem_insert_of_mem w)⟩

def SparseWords (C : Finset (Rot E)) (l : ℕ) (η : ℝ) (m : ℕ) :=
  ∀ S ⊆ C^l, UDSeparated S η → SmallAverages m S point

variable [Nontrivial E]

theorem SparseWords.grow (h : SparseWords C l η m) (pr : ProbeCost E p j ε 1)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ η) (small : η+η ≤ ε)
    (as : A ⊆ C^l) (sa : UDSeparated A η) (bs : B ⊆ C^r) (sb : UDSeparated B η)
    (time : r+r ≤ l) (hp : 0 < N)
    (many : 2^(112*finrank ℝ E)*m < A.card)
    (more : N^j*(2^(112*finrank ℝ E)*m) < B.card) :
    ∃ W ∈ (insert 1 A)^p, ∃ T ⊆ B.image (fun Y => ⁅Y,W⁆),
      UDSeparated T η ∧ N < T.card := by
  by_contra! few
  have sv := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) more)
  obtain ⟨b,q,v⟩ := pr.commutes sv pos small hp few
  have rich : 2^(112*finrank ℝ E)*m < b.card :=
    lt_of_mul_lt_mul_left (more.trans_le q.2.2) (Nat.zero_le _)
  obtain ⟨X,x⟩ := q.2.1
  let F := fun Y => X⁻¹ * Y
  have sub : b.image F ⊆ C^l := by
    intro Y y
    obtain ⟨Z,z,rfl⟩ := mem_image.mp y
    exact pow_subset_pow_right one time
      (sym_word_mul (sym_word_inv sym (bs (q.1 x))) (bs (q.1 z)))
  have sep : UDSeparated (b.image F) η := by
    intro Y y Z z ne
    obtain ⟨U,u,rfl⟩ := mem_image.mp y
    obtain ⟨V,w,rfl⟩ := mem_image.mp z
    unfold F
    rw [ud.left]
    exact sb _ (q.1 u) _ (q.1 w) (fun e => ne (congrArg F e))
  have eq := card_image_of_injective b (show Function.Injective F from fun _ _ e => mul_left_cancel e)
  refine (h A as sa).conflict (h _ sub sep) many (by rwa [eq]) ?_
  intro U u V w
  obtain ⟨Y,y,rfl⟩ := mem_image.mp w
  exact v X x Y y U u

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Fine phase labels on the large plane imply the hereditary small-mean test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable [Nontrivial E] {P : Submodule ℝ E} [Nontrivial P]
  {J K : E →L[ℝ] E} {F G B₀ : Finset (Rot P)} {X₀ : Rot P} {ρ τ d : ℝ}

theorem PlaneBounds.row_count
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ F, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (sep : UDSeparated F d) (x : X₀ ∈ F) :
    (F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫).card ≤ 2^((l+3)*2) := by
  let a := F.filter fun Y => 1/50 < ⟪point X₀,point Y⟫
  choose R w h using fun Y : a => lift Y.val (mem_filter.mp Y.property).1
  obtain ⟨V,v,g⟩ := lift _ x
  let f := fun Y : a => V⁻¹ * R Y
  have c (Y : a) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ v _ (w Y)
  have b (Y : a) (_ : Y ∈ univ) : 1/100 < bias J (f Y) :=
    high_lift g (h Y) p.price sm dim (mem_filter.mp Y.property).2
  obtain ⟨q,num,eq⟩ := p.arc.labels c b
  have inj : Function.Injective q := by
    intro Y Z e
    have n := eq Y (mem_univ _) Z (mem_univ _) e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    have a₁ := (p.aligned (w Y) (w Z) (h Y) (h Z) n).trans ok
    exact Subtype.ext (by_contra fun t => (sep _ (mem_filter.mp Y.property).1
      _ (mem_filter.mp Z.property).1 t).not_ge a₁)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at num
  exact num

variable [DecidableEq (Rot P)]

theorem PlaneBounds.sparse
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (dim : 500*dR Pᗮ ≤ dR P) (sm : σ ≤ 1/1000) (ok : τ ≤ d)
    (lift : ∀ Y ∈ B₀^n, ∃ U ∈ D, Shadows P.subtypeₗᵢ U Y σ)
    (cheap : (l+3)*2+8 ≤ m) :
    SparseWords B₀ n d (2^m) := by
  intro A a z B b count
  have large : 200*2^((l+3)*2) ≤ B.card := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) cheap).trans count)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  exact mean_by_rows B large (fun _ x =>
    p.row_count dim sm ok (fun _ i => lift _ (a (b i))) (fun _ i _ j => z _ (b i) _ (b j)) x)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Initial nets at a fixed coarse scale and the ambient volume estimate for separated words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_volume (d : finrank ℝ (F' i) ≤ m) (high : 16*m^2 ≤ N) :
    Shadow P i S (1/2000) (2^N) := by
  apply shadow_net (by norm_num)
  intro A _ g
  have a := ball_count A (fun X => op (P i X)) (l := 16)
    (by norm_num : (0:ℝ) < 1/4000)
    (by norm_num : (1:ℝ)+1/4000 ≤ 2^16*(1/4000)) (fun _ _ => norm_op _)
    (fun X x Y y e => (by norm_num : (1:ℝ)/4000 + 1/4000 ≤ 1/2000).trans
      (g _ x _ y e).le)
  rw [← (LinearMap.toContinuousLinearMap :
    (F' i →ₗ[ℝ] F' i) ≃ₗ[ℝ] F' i →L[ℝ] F' i).finrank_eq,finrank_linearMap,← sq] at a
  exact a.trans (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left d 2)).trans high))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An alphabet at inverse polynomial separation contains at most exponentially many words in a cubic dimension allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


variable {t : ℕ} {S : Finset (Rot E)}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem ambient_volume (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13700000)
    (dim : finrank ℝ E ≤ n) (sep : UDSeparated S (invPower n 5)) :
    S.card ≤ 2^(n^3) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have p := invPower_pos large 6
  have z : n^(4+3) ≤ 2^n := (local_power_size big hi (by decide : 4+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)).trans lo))
  have cost : invPower n 6 + invPower n 6 ≤ invPower n 5 := by
    rw [← two_mul]
    exact invPower_gain large (by decide) (by norm_num)
  have a := ball_count S op p (local_size (k := 4) large z)
    (fun _ _ => norm_op _) (fun X x Y y e => cost.trans (sep _ x _ y e).le)
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,
    finrank_linearMap] at a
  exact a.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left n (Nat.mul_le_mul dim dim)).trans_eq (by ring)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Select a window of lengths where fine records are controlled by a previous coarse packing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable {v w B : ℕ}

omit [Nontrivial E] in
theorem chunk_window (one : 1 ∈ C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n) (vg : 16 ≤ v) (wp : 0 < w)
    (endpt : n^3 < (v/2)^r*B) (len : w^r ≤ l)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (sub : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card) :
    ∃ m A b, m*w ≤ l ∧ B ≤ b ∧ A ⊆ C^m ∧ UDSeparated A (invPower n 5) ∧
      2^b ≤ A.card ∧ ∀ T ⊆ C^(m*w), UDSeparated T ε → T.card ≤ 2^(v*b) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  by_contra! bad
  have go (j : ℕ) (h : j ≤ r) :
      ∃ A ⊆ C^(w^j), UDSeparated A (invPower n 5) ∧ 2^((v/2)^j*B) ≤ A.card := by
    induction j with
    | zero => exact ⟨S,by simpa,sep,by simpa⟩
    | succ j ih =>
      obtain ⟨A,a,g,d⟩ := ih (by omega)
      have z : w^j*w ≤ l := by rw [← pow_succ];exact (Nat.pow_le_pow_right wp h).trans len
      have base : B ≤ (v/2)^j*B := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      obtain ⟨T,u,x,y⟩ := bad _ A _ z base a g d
      have e := u.trans (pow_subset_pow_right one z)
      obtain ⟨F,f,b,c⟩ := pay.raise (invPower_pos large _).le e x (by omega : 4 ≤ v) base y
      rw [pow_succ,pow_succ',mul_assoc]
      exact ⟨F,f.trans u,b,c⟩
  obtain ⟨A,_,g,d⟩ := go r le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) endpt).not_ge
    (d.trans (ambient_volume big lo hi dim g))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Lift every word in a restricted alphabet to a word of the same length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

theorem sym_in (sub : ∀ X ∈ C, X ∈ H) : ∀ X ∈ symmetric C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with z|z
  · exact sub _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact H.inv_mem (sub _ u)

theorem sym_small (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (pos : 0 ≤ δ)
    (each : ∀ X ∈ C, Motion P b X δ) : ∀ X ∈ symmetric C, Motion P b X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact act.zero pos
  rcases mem_union.mp x with z|z
  · exact each _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  intro i h
  rw [act.inv i (sub _ u)]
  simpa only [inv_one] using (ud.inv (P i U) 1).trans_le (each _ u i h)

variable [DecidableEq (Rot (F' i))] {A' : Finset (Rot (F' i))} {X' : Rot (F' i)}

theorem Actions.lift_one (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ symmetric A') :
    ∃ X ∈ symmetric C, P i X = X' := by
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,mem_insert_self _ _,act.unit _⟩
  rcases mem_union.mp x with z|z
  · obtain ⟨U,u,rfl⟩ := mem_image.mp (le z)
    exact ⟨U,mem_insert_of_mem (mem_union_left _ u),rfl⟩
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp z
  obtain ⟨U,u,rfl⟩ := mem_image.mp (le v)
  exact ⟨U⁻¹,mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨_,u,rfl⟩)),
    act.inv i (sub _ u)⟩

theorem Actions.lift_word (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ (symmetric A')^p) :
    ∃ X ∈ (symmetric C)^p, P i X = X' := by
  induction p generalizing X' with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(act.unit i).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x
    obtain ⟨A,u,B,v,rfl⟩ := mem_mul.mp x
    obtain ⟨U,h,rfl⟩ := ih u
    obtain ⟨V,g,rfl⟩ := act.lift_one sub le v
    exact ⟨U*V,by rw [pow_succ];exact mul_mem_mul h g,
      act.mul i (closed_word (sym_in sub) h) (sym_in sub _ g)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Use the inductive packing theorem on one restriction with a fine cover of products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_coarse (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (ih : CoveredProducts p n M N) (dim : finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹)
    (sh : Shadow P i ((symmetric C)^p) δ (2^N)) :
    Shadow P i C (1/2000) M := by
  obtain ⟨W,u,v,g⟩ := ud.net (C.image (P i)) (by norm_num : (0:ℝ) ≤ 1/2000)
  obtain ⟨B,a,d⟩ := sh
  refine ⟨W,?_,fun X x => g _ (mem_image_of_mem _ x)⟩
  refine (ih W (B.image op) dim (card_image_le.trans a) v ?_).le
  intro Z z
  obtain ⟨U,h,rfl⟩ := act.lift_word sub u z
  obtain ⟨V,y,q⟩ := d U h
  exact ⟨_,mem_image_of_mem _ y,q.trans fine⟩

theorem sym_subset (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : S ⊆ C^l) :
    symmetric S ⊆ C^l := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact one_mem_pow one
  rcases mem_union.mp x with z|z
  · exact inside z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact sym_word_inv sym (inside u)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A small-displacement alphabet has the improved coarse cost on all summands, including the marked ones. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

theorem nearby_powers (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) :
    (symmetric T)^p ⊆ nearby P b C l ρ := by
  have u : T ⊆ C^r := inside.trans (filter_subset _ _)
  have d := sym_small act (fun _ x => closed_word sub (u x))
    pos (b := b) (fun _ x => (mem_filter.mp (inside x)).2)
  intro X x
  exact mem_filter.mpr ⟨pow_subset_pow_right one time (word_charge (sym_subset one sym u) x),
    (act.word (sym_in (fun _ v => closed_word sub (u v))) d x).mono slack⟩

omit [DecidableEq (Rot E)] in
theorem Shadow.sub (sh : Shadow P i S δ N) (d : T ⊆ S) : Shadow P i T δ N := by
  obtain ⟨A,a,v⟩ := sh
  exact ⟨A,a,fun _ x => v _ (d x)⟩

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_descend (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) (small : σ ≤ 1/2000)
    (ih : CoveredProducts p n M N) (dim : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹) (mp : 1 ≤ M)
    (mesh : ∀ i ∈ c, i ∉ b → Shadow P i (nearby P b C l ρ) δ (2^N)) :
    ∀ i ∈ c, Shadow P i T (1/2000) M := by
  intro i h
  by_cases w : i ∈ b
  · refine ⟨{1},by simpa,fun X x => ⟨1,mem_singleton_self _,?_⟩⟩
    exact ((mem_filter.mp (inside x)).2 _ w).trans small
  have a : T ⊆ C^r := inside.trans (filter_subset _ _)
  exact chunk_coarse act (fun _ v => closed_word sub (a v)) ih (dim _ h) fine
    ((mesh _ h w).sub (nearby_powers act sub one sym inside pos time slack))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A single explicit net bound for every precision in the descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {t i k b : ℕ}

theorem abel_cost_bound {η : ℝ} (big : 6000001 ≤ n) (d : finrank ℝ E ≤ n)
    (le : η ≤ invPower n (4*k+31)) (size : n^(k+3) ≤ 2^l) :
    AbelCost E η (invPower n k) (2^(l*finrank ℝ E)) := by
  intro I inst s R ne c
  have p := invPower_pos big (2*k+20)
  have small : invPower n (2*k+20) < 1 := (invPower_tiny big (by omega)).trans_lt (by norm_num)
  have q := invPower_gain big (by omega : k+1 < k+2) (by norm_num : (4:ℝ) ≤ 6000001)
  have h := c.price_aux p.le small (invPower_pos big (4*k+30)).le
    (invPower_pos big (2*k+6)) (invPower_pos big (k+2)) (local_size big size) q
    (local_price_fit big k) (local_price_room big k) d le_rfl
    ((add_le_add_left le _).trans (local_price_reserve big k).1)
  obtain ⟨b,z,g⟩ := shrink_cost (R := R) ne (add_nonneg (invPower_pos big _).le
    (mul_nonneg (by positivity) p.le)) h
  exact ⟨b,z,fun i hi j hj => (g i hi j hj).trans (local_price_reserve big k).2⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
