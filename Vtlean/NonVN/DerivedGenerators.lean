import Vtlean.NonVN.Milnor
import Vtlean.NonVN.Refine

/-!
# Short generators for each derived layer

All conjugators are measured using S throughout the construction.
The error parameter ν is kept uniform over the derived series.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Subgroup
open scoped commutatorElement
variable {S T : Finset G} {m i : ℕ} {w R W ν : ℝ}

/-- The draft uses a⁻¹b⁻¹ab while Mathlib uses aba⁻¹b⁻¹. -/
def bracket (a b : G) : G := ⁅a⁻¹,b⁻¹⁆

theorem bracket_def (a b : G) : bracket a b = a⁻¹*b⁻¹*a*b := by
  simp [bracket,commutatorElement_def]

def brackets (T : Finset G) : Finset G := by
  classical
  exact (T ×ˢ T).image (fun p => bracket p.1 p.2)

@[simp] theorem mem_brackets {z : G} :
    z ∈ brackets T ↔ ∃ a ∈ T, ∃ b ∈ T, bracket a b = z := by
  classical
  simp only [brackets,Finset.mem_image,Prod.exists,Finset.mem_product]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,⟨ha,hb⟩,rfl⟩

theorem brackets_symm (T : Finset G) : ∀ t ∈ brackets T, t⁻¹ ∈ brackets T := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp ht
  exact mem_brackets.mpr ⟨b,hb,a,ha,(commutatorElement_inv _ _).symm⟩

theorem brackets_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) :
    brackets T ⊆ ball S (4*w) := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp ht
  rw [bracket_def, show 4*w = w+w+w+w by ring]
  exact mem_ball_mul (by positivity) hw (mem_ball_mul (by positivity) hw
    (mem_ball_mul hw hw (mem_ball_inv (hT ha)) (mem_ball_inv (hT hb))) (hT ha)) (hT hb)

theorem normal_brackets {N : Subgroup G} [N.Normal] (hT : closure (T : Set G) = N) :
    normalClosure (brackets T : Set G) = ⁅N,N⁆ := by
  apply le_antisymm
  · apply normalClosure_le_normal
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp hz
    exact commutator_mem_commutator (N.inv_mem (hT.le (Subgroup.subset_closure ha)))
      (N.inv_mem (hT.le (Subgroup.subset_closure hb)))
  let K := normalClosure (brackets T : Set G)
  let q := QuotientGroup.mk' K
  have hq : ∀ x y : G, bracket x y ∈ K ↔ Commute (q x) (q y) := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    change q ⁅x⁻¹,y⁻¹⁆ = 1 ↔ _
    rw [map_commutatorElement,map_inv,map_inv,commutatorElement_eq_one_iff_commute,
      Commute.inv_inv_iff]
  rw [← hT,commutator_le]
  intro x hx y hy
  rw [← QuotientGroup.eq_one_iff]
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
  induction hx, hy using Subgroup.closure_induction₂ with
  | mem a b ha hb => exact (hq a b).mp (subset_normalClosure (mem_brackets.mpr ⟨a,ha,b,hb,rfl⟩))
  | one_left x _ => rw [map_one]; exact Commute.one_left _
  | one_right x _ => rw [map_one]; exact Commute.one_right _
  | mul_left _ _ _ _ _ _ h h' => rw [map_mul]; exact h.mul_left h'
  | mul_right _ _ _ _ _ _ h h' => rw [map_mul]; exact h.mul_right h'
  | inv_left _ _ _ _ h => rw [map_inv]; exact h.inv_left
  | inv_right _ _ _ _ h => rw [map_inv]; exact h.inv_right

/-- One contraction with a constant error. -/
theorem contraction_step (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16) (t : ℝ) :
    2*(t/4+2*ν)^2 + ν ≤ t^2/4+2*ν := by
  nlinarith [sq_nonneg (t-8*ν), mul_nonneg hν (show 0 ≤ 1-16*ν by linarith)]

theorem quadratic_contraction (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16)
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (h : ∀ n, A (n+1) ≤ 2*(A n)^2 + ν) (i : ℕ) :
    A i ≤ (4*A 0)^(2^i : ℕ)/4 + 2*ν := by
  induction i with
  | zero => simp only [pow_zero,pow_one]; linarith
  | succ i ih =>
    rw [pow_succ, pow_mul]
    exact (h i).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA i) ih 2) (by norm_num : (0:ℝ) ≤ 2)) ν).trans
      (contraction_step hν hsmall _))

def layer (S T : Finset G) (m : ℕ) : ℕ → Finset G
  | 0 => T
  | i + 1 => conjugates S (brackets (layer S T m i)) (m-1)

def lengthBudget (w : ℝ) (m i : ℕ) : ℝ := 4^i * (w + m) - m

def displacementBudget (ν : ℝ) (i : ℕ) : ℝ :=
  (1/25)^(2^i : ℕ) / 4 + 2*ν

theorem layer_symm (hs : ∀ t ∈ T, t⁻¹ ∈ T) (S : Finset G) (m i : ℕ) :
    ∀ t ∈ layer S T m i, t⁻¹ ∈ layer S T m i := by
  cases i with
  | zero => exact hs
  | succ i => exact conjugates_symm (brackets_symm _) _ _

theorem layer_succ {t : G} (ht : t ∈ layer S T m (i+1)) :
    ∃ a ∈ layer S T m i, ∃ b ∈ layer S T m i, ∃ g ∈ ball S (m:ℝ),
      g⁻¹*bracket a b*g = t := by
  obtain ⟨z,hz,g,hg,rfl⟩ := mem_conjugates.mp ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp hz
  exact ⟨a,ha,b,hb,g,ball_mono (Nat.cast_le.mpr (Nat.sub_le _ _)) hg,rfl⟩

theorem length_nonneg (hw : 0 ≤ w) (m i : ℕ) : 0 ≤ lengthBudget w m i := by
  unfold lengthBudget
  have h : 1 ≤ (4:ℝ)^i := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ w + m by positivity)]

theorem layer_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) (m i : ℕ) :
    layer S T m i ⊆ ball S (lengthBudget w m i) := by
  induction i with
  | zero => simpa [layer,lengthBudget] using hT
  | succ i ih =>
    rw [layer]
    refine (conjugates_length (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (length_nonneg hw m i))
      (brackets_length (length_nonneg hw _ _) ih) (m-1)).trans (ball_mono ?_)
    unfold lengthBudget
    rw [pow_succ]
    linarith [show ((m-1 : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1]

theorem layer_short {n : ℕ} (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hW : 4^n * (w + m) ≤ W) (hi : i ≤ n) :
    layer S T m i ⊆ ball S W := by
  refine (layer_length hw hT m i).trans (ball_mono (le_trans ?_ hW))
  unfold lengthBudget
  exact (sub_le_self _ (Nat.cast_nonneg m)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi) (by positivity))

theorem derived_normal (N : Subgroup G) [N.Normal] (n : ℕ) : (derived N n).Normal := by
  induction n with
  | zero => exact (inferInstance : N.Normal)
  | succ n ih =>
    rw [derived]
    exact commutator_normal _ _

theorem layer_generates {N : Subgroup G} [N.Normal] {n : ℕ}
    (hS : closure (S : Set G) = ⊤) (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hgen : closure (T : Set G) = N)
    (hW : 4^n * (w + m) ≤ W) (hcost : (m:ℝ)*(m+4*W+1) ≤ R)
    (hvol : (ball S R).card < 2^m) (hi : i ≤ n) :
    closure (layer S T m i : Set G) = derived N i := by
  induction i with
  | zero => exact hgen
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hW' : 0 ≤ W := (show 0 ≤ 4^n * (w + m) by positivity).trans hW
    have hn := derived_normal N i
    rw [layer,derived,milnor hS (by positivity : 0 ≤ 4*W)
      (brackets_length hW' (layer_short hw hT hW hi')) hcost hvol]
    exact normal_brackets (ih hi')

/-- The required commutator estimate is uniform for a and b in the
original W-ball and a conjugator in the original m-ball. -/
def CommBound (S : Finset G) (W : ℝ) (m : ℕ) (ν : ℝ) (d : G → ℝ) : Prop :=
  ∀ a ∈ ball S W, ∀ b ∈ ball S W, ∀ g ∈ ball S (m:ℝ), ∀ A : ℝ, 0 ≤ A →
    d a ≤ A → d b ≤ A → d (g⁻¹*bracket a b*g) ≤ 2*A^2+ν

theorem layer_displacement {n : ℕ} {d : G → ℝ}
    (hw : 0 ≤ w) (hT : T ⊆ ball S w) (hW : 4^n * (w + m) ≤ W)
    (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16) (hcomm : CommBound S W m ν d)
    (hd : ∀ t ∈ T, d t ≤ 1/100) (hi : i ≤ n) :
    ∀ t ∈ layer S T m i, d t ≤ displacementBudget ν i := by
  induction i with
  | zero =>
    intro t ht
    change t ∈ T at ht
    simp only [displacementBudget,pow_zero,pow_one]
    linarith [hd t ht]
  | succ i ih =>
    intro t ht
    obtain ⟨a,ha,b,hb,g,hg,rfl⟩ := layer_succ ht
    have hi' := Nat.le_of_succ_le hi
    have hshort := layer_short hw hT hW hi'
    have hh : 0 ≤ displacementBudget ν i := by unfold displacementBudget; positivity
    apply (hcomm a (hshort ha) b (hshort hb) g hg _ hh (ih hi' _ ha) (ih hi' _ hb)).trans
    unfold displacementBudget
    rw [pow_succ (2:ℕ) i,pow_mul]
    exact contraction_step hν hsmall _

end Vtlean.NonVN
