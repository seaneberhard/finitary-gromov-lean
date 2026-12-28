/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldBatch

/-! Construct a list of tests recursively, compressing each completed
batch. This keeps only the earlier siblings along a path in the tree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable {B H h j L : ℕ} {t : ℕ → ℕ}

theorem collect_batches (one : 1 ∈ D) (xp : 0 ≤ ξ) (sd : σ ≤ τ) (dp : 1 ≤ d)
    (make : ∀ Q ⊆ D^d, Q.card ≤ 1+B*k →
      ∃ (s : List (Rot E × Rot E)) (P : Finset (Rot E)), s.length = L ∧ P.card ≤ k ∧ Batch D (A ∪ Q) η ρ ξ σ τ d s P)
    (hj : j ≤ B) :
    ∃ (l : List (Rot E × Rot E)) (P : Finset (Rot E)), l.length = j*L ∧ P.card ≤ 1+j*k ∧ 1 ∈ P ∧ Batch D A η ρ ξ σ τ d l P := by
  induction j with
  | zero => exact ⟨[],{1},by simp,by simp,mem_singleton_self _,Batch.start one xp⟩
  | succ j ih =>
    obtain ⟨l,P,ll,c,o,f⟩ := ih (Nat.le_of_succ_le hj)
    have e := c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_of_succ_le hj)) 1)
    obtain ⟨s,Q,ss,a,g⟩ := make P f.words e
    refine ⟨l++s,P ∪ Q,?_,?_,mem_union_left Q o,f.append g sd xp dp⟩
    · rw [List.length_append,ll,ss,Nat.succ_mul]
    · exact (card_union_le P Q).trans
        ((Nat.add_le_add c a).trans_eq (by rw [Nat.succ_mul,add_assoc]))

def tolerance (t : ℕ → ℕ) (i : ℕ) : ℝ := ((t i:ℝ)^2)⁻¹

/-- The arity is B and the tree height is H. At most k words
represent a completed subtree. The word length increases by m per level. -/
structure Schedule (n B H k m : ℕ) (t : ℕ → ℕ) (ρ ξ σ : ℝ) : Prop where
  positive : 1 ≤ k
  slots : 1+B*k ≤ m
  width : m ≤ n
  gain : 32*n^3 ≤ 2^k
  nonneg : 0 ≤ ξ
  initial : tolerance t 0 ≤ ρ
  strong : ∀ i ≤ H, σ ≤ tolerance t i
  base : ∀ i < H, 4096 ≤ t i
  size : ∀ i < H, n ≤ t i
  probes : ∀ i < H, k ≤ t i
  cross : ∀ i < H, (m:ℝ)^i*((m:ℝ)^i*ξ) ≤ ((t i:ℝ)^24)⁻¹
  next : ∀ i < H, tolerance t (i+1) ≤ ((t i:ℝ)^24)⁻¹

def Failure (D A : Finset (Rot E)) (η ξ σ : ℝ) : Prop :=
  ∃ U V, V ∈ D ∧ Meets A U σ ∧ Meets A V ξ ∧ η < ce U V

variable [FiniteDimensional ℝ E]

theorem grow_tree (sch : Schedule n B H k m t ρ ξ σ) (dim : finrank ℝ E ≤ n)
    (one : 1 ∈ D) (bad : ∀ Q ⊆ D^(m^H), Q.card ≤ H*m → Failure D Q η ξ σ)
    (hh : h ≤ H) (sub : A ⊆ D^(m^H)) (card : A.card + h*m ≤ H*m) :
    ∃ (l : List (Rot E × Rot E)) (P : Finset (Rot E)), l.length = B^h ∧ P.card ≤ k ∧ Batch D A η ρ ξ σ (tolerance t h) (m^h) l P := by
  induction h generalizing A with
  | zero =>
    obtain ⟨U,V,v,a,b,e⟩ := bad A sub (le_trans (Nat.le_add_right _ _) card)
    rw [pow_zero,pow_zero]
    exact ⟨[(U,V)],{V},rfl,by simpa only [card_singleton] using sch.positive,
      Batch.single v a b e sch.nonneg sch.initial⟩
  | succ h ih =>
    have mp : 1 ≤ m := le_trans (Nat.le_add_right _ _) sch.slots
    have h₀ := Nat.le_of_succ_le hh
    have loc : D^(m^h) ⊆ D^(m^H) :=
      pow_subset_pow_right one (Nat.pow_le_pow_right mp h₀)
    have make (Q : Finset (Rot E)) (s : Q ⊆ D^(m^h)) (c : Q.card ≤ 1+B*k) :
        ∃ (l : List (Rot E × Rot E)) (P : Finset (Rot E)), l.length = B^h ∧ P.card ≤ k ∧
          Batch D (A ∪ Q) η ρ ξ σ (tolerance t h) (m^h) l P := by
      apply ih h₀ (union_subset sub (subset_trans s loc))
      have a := c.trans sch.slots
      have u := card_union_le A Q
      rw [Nat.succ_mul] at card
      omega
    obtain ⟨l,P,len,cp,o,f⟩ := collect_batches one sch.nonneg (sch.strong h h₀)
      (one_le_pow₀ mp) make (le_refl B)
    have cm := cp.trans sch.slots
    have small (Y : Rot E) (y : Y ∈ P) (Z : Rot E) (z : Z ∈ P) :
        ce Y Z ≤ ((t h:ℝ)^24)⁻¹ := by
      have s := f.within Y y Z z
      push_cast at s
      exact s.trans (sch.cross h hh)
    obtain ⟨Q,q,c,d⟩ := compress (sch.base h hh) (sch.size h hh) dim
      (cm.trans sch.width) sch.gain (sch.probes h hh) o small
    have test : Detects Q P (tolerance t (h+1)) (tolerance t h) :=
      fun V v => d V (fun Y y => (v Y y).trans (sch.next h hh))
    rw [pow_succ' B, pow_succ m]
    exact ⟨l,Q,len,c,f.promote q one cm sch.nonneg test⟩

/-- Some choice of probes rules out every further witness. -/
theorem termination (sch : Schedule n B H k m t ρ ξ σ) (dim : finrank ℝ E ≤ n)
    (one : 1 ∈ D) (rp : 0 ≤ ρ) (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (room : 2*((B^H:ℕ):ℝ)*ρ + 2*((2:ℝ)^j)⁻¹ ≤ η) :
    ∃ Q ⊆ D^(m^H), Q.card ≤ H*m ∧ ¬Failure D Q η ξ σ := by
  by_contra! bad
  obtain ⟨l,_,len,_,f⟩ := grow_tree sch dim one bad (le_refl H)
    (empty_subset _) (by simp)
  rw [← len] at room enough
  exact enough.not_ge (chain_length f.chain rp room)

end BGT.Gap.Power.Rotations.ShortProbes
