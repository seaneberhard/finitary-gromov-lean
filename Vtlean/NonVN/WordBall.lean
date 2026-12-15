import Vtlean.NonVN.Target

/-!
# Real word balls

Transport and cardinality lemmas for arbitrary finite markings. Equality
is decided locally by classical choice, never by an assumption on the group.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R r : ℝ} {x y : G}

@[simp] theorem mem_alphabet :
    x ∈ alphabet S ↔ x = 1 ∨ x ∈ S ∨ x⁻¹ ∈ S := by
  classical
  simp only [alphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_inv']

@[simp] theorem one_alphabet (S : Finset G) : 1 ∈ alphabet S :=
  mem_alphabet.mpr (Or.inl rfl)

theorem letters (hx : x ∈ S) : x ∈ alphabet S :=
  mem_alphabet.mpr (.inr (.inl hx))

@[simp] theorem inv_alphabet : x⁻¹ ∈ alphabet S ↔ x ∈ alphabet S := by
  simp only [mem_alphabet, inv_eq_one, inv_inv]
  tauto

@[simp] theorem one_ball (S : Finset G) (R : ℝ) : 1 ∈ ball S R := by
  classical
  exact Finset.one_mem_pow (one_alphabet S)

theorem card_pos (S : Finset G) (R : ℝ) : (0 : ℝ) < (ball S R).card :=
  Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_ball S R⟩

theorem ball_mono (h : r ≤ R) : ball S r ⊆ ball S R := by
  classical
  exact Finset.pow_subset_pow_right (one_alphabet S) (Nat.floor_mono h)

theorem alphabet_mono (h : S ⊆ T) : alphabet S ⊆ alphabet T := by
  intro a ha
  rcases mem_alphabet.mp ha with rfl | ha | ha
  · exact one_alphabet _
  · exact letters (h ha)
  · exact mem_alphabet.mpr (.inr (.inr (h ha)))

theorem ball_mono_set (h : S ⊆ T) : ball S R ⊆ ball T R := by
  classical
  exact Finset.pow_subset_pow_left (alphabet_mono h)

theorem subset_ball (hR : 1 ≤ R) : S ⊆ ball S R := by
  classical
  exact fun _ hx => Finset.subset_pow (one_alphabet S)
    (Nat.ne_of_gt ((Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by simpa))) (letters hx)

theorem mem_ball_mul (hr : 0 ≤ r) (hR : 0 ≤ R) (hx : x ∈ ball S r)
    (hy : y ∈ ball S R) : x * y ∈ ball S (r + R) := by
  classical
  have h : ⌊r⌋₊ + ⌊R⌋₊ ≤ ⌊r + R⌋₊ :=
    (Nat.le_floor_iff (add_nonneg hr hR)).mpr (by
      rw [Nat.cast_add]
      exact add_le_add (Nat.floor_le hr) (Nat.floor_le hR))
  apply Finset.pow_subset_pow_right (one_alphabet S) h
  rw [pow_add]
  exact Finset.mul_mem_mul hx hy

theorem mem_ball_pow {n : ℕ} (hr : 0 ≤ r) (hx : x ∈ ball S r) :
    x ^ n ∈ ball S ((n : ℝ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mem_ball_mul (by positivity) hr ih hx

private theorem pow_words (S : Finset G) (n : ℕ) (x : G) :
    x ∈ ball S n ↔ ∃ w : List G,
      (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.length ≤ n ∧ w.prod = x := by
  classical
  simp only [ball, Nat.floor_natCast]
  induction n generalizing x with
  | zero =>
    simp [Finset.mem_one, eq_comm]
  | succ n ih =>
    rw [pow_succ', Finset.mem_mul]
    constructor
    · rintro ⟨g,hg,y,hy,rfl⟩
      obtain ⟨w,hw,hn,rfl⟩ := (ih y).mp hy
      rcases mem_alphabet.mp hg with rfl | h
      · exact ⟨w,hw,hn.trans (Nat.le_succ _), by simp⟩
      · exact ⟨g::w, by simpa only [List.forall_mem_cons] using And.intro h hw,
          Nat.succ_le_succ hn, rfl⟩
    · rintro ⟨w,hw,hn,rfl⟩
      cases w with
      | nil => exact ⟨1, one_alphabet _, 1, Finset.one_mem_pow (one_alphabet _), one_mul _⟩
      | cons g w =>
        rw [List.forall_mem_cons] at hw
        exact ⟨g,mem_alphabet.mpr (.inr hw.1),w.prod,
          (ih _).mpr ⟨w,hw.2,Nat.le_of_succ_le_succ hn,rfl⟩,rfl⟩

/-- Identity padding and the floor give exactly the unpadded words in S and its
inverses, with the same quantifiers as the September OuterScale.wordBall. -/
theorem mem_ball_iff (hR : 0 ≤ R) :
    x ∈ ball S R ↔ ∃ w : List G,
      (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ R ∧ w.prod = x := by
  have h := pow_words S ⌊R⌋₊ x
  simpa only [ball, Nat.floor_natCast, Nat.le_floor_iff hR] using h

theorem mem_ball_inv (hx : x ∈ ball S r) : x⁻¹ ∈ ball S r := by
  classical
  suffices h : ∀ (n : ℕ) (z : G), z ∈ alphabet S ^ n → z⁻¹ ∈ alphabet S ^ n from
    h _ _ hx
  intro n
  induction n with
  | zero => simp [Finset.mem_one]
  | succ n ih =>
    intro z hz
    rw [pow_succ, Finset.mem_mul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    rw [mul_inv_rev, pow_succ']
    exact Finset.mul_mem_mul (inv_alphabet.mpr hb) (ih a ha)

/-- If a generator and its inverse never enlarge a ball at one step, every
word stays in that ball. This avoids choosing shortest words. -/
private theorem full_of_stable (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ)
    (h : ball S (n + 1 : ℕ) ⊆ ball S n) : ∀ z, z ∈ ball S n := by
  classical
  have step (a b : G) (ha : a ∈ ball S n) (hb : b ∈ alphabet S) :
      a * b ∈ ball S n := by
    apply h
    simp only [ball, Nat.floor_natCast] at ha ⊢
    rw [pow_succ]
    exact Finset.mul_mem_mul ha hb
  intro z
  have hz : z ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  exact Subgroup.closure_induction_right (p := fun a _ => a ∈ ball S n)
    (one_ball S _)
    (fun x _ y hy hx => step x y hx (letters hy))
    (fun x _ y hy hx => step x _ hx (inv_alphabet.mpr (letters hy))) hz

theorem trivial_growth (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    ⌊R⌋₊ + 1 ≤ (ball S R).card := by
  classical
  suffices aux : ∀ n : ℕ, (n : ℝ) ≤ R → n + 1 ≤ (ball S n).card by
    exact (aux ⌊R⌋₊ (Nat.floor_le hR)).trans (Finset.card_le_card (ball_mono (Nat.floor_le hR)))
  intro n
  induction n with
  | zero =>
    intro _
    exact Finset.card_pos.mpr ⟨1, one_ball _ _⟩
  | succ n ih =>
    intro hn
    have hr : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hstrict : ball S n ⊂ ball S (n + 1 : ℕ) :=
      ⟨ball_mono hr, fun h => hne fun z =>
        ball_mono (hr.trans hn) (full_of_stable hS n h z)⟩
    exact Nat.succ_le_of_lt ((ih (hr.trans hn)).trans_lt (Finset.card_lt_card hstrict))

theorem radius_lt_card (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    R < (ball S R).card := by
  have h : ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ (ball S R).card := by
    exact_mod_cast trivial_growth hS hne hR
  push_cast at h
  exact (Nat.lt_floor_add_one R).trans_le h

theorem nonVN_not_full (hG : ¬ Group.IsVirtuallyNilpotent G) (S : Finset G) (R : ℝ) :
    ¬ ∀ x, x ∈ ball S R := by
  intro h
  have : Finite G := Finite.of_finite_univ ((ball S R).finite_toSet.subset (fun x _ => h x))
  exact hG ⟨⊥, Group.isNilpotent_of_subsingleton, Subgroup.finiteIndex_of_finite⟩

theorem growth_iff_exp {b : ℝ} :
    growthTerm b R ≤ log ((ball S R).card : ℝ) ↔ exp (growthTerm b R) ≤ (ball S R).card :=
  Real.le_log_iff_exp_le (card_pos S R)

theorem growth_iff_rpow {b : ℝ} (hR : 1 ≤ R) :
    growthTerm b R ≤ log ((ball S R).card : ℝ) ↔
      R ^ (b * log R / (log (exp 1 + log R)) ^ 4) ≤ ((ball S R).card : ℝ) := by
  rw [growth_iff_exp, Real.rpow_def_of_pos (by linarith : 0 < R)]
  unfold growthTerm
  ring_nf

end Vtlean.NonVN
