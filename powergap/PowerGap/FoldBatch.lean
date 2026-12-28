/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldChain

/-! Combining two consecutive lists of tests. The probes of the first
list are retained during the construction of the second. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

def Meets (A : Finset (Rot E)) (U : Rot E) (δ : ℝ) : Prop :=
  ∀ Y ∈ A, ce U Y ≤ δ

structure Batch (D A : Finset (Rot E)) (η ρ ξ σ τ : ℝ) (d : ℕ)
    (l : List (Rot E × Rot E)) (P : Finset (Rot E)) : Prop where
  chain : Chain η ρ l
  words : P ⊆ D^d
  outside : ∀ V ∈ P, Meets A V (d*ξ)
  within : ∀ V ∈ P, Meets P V (d*(d*ξ))
  old : ∀ v ∈ l, Meets A v.1 σ
  decode : ∀ V, Meets P V τ → ∀ v ∈ l, ce V v.2 ≤ ρ

omit [DecidableEq (Rot E)] in
theorem ce_one (U : Rot E) : ce 1 U = 0 := by simp [ce,ud]

namespace Batch

theorem start (one : 1 ∈ D) (xp : 0 ≤ ξ) :
    Batch D A η ρ ξ σ τ d [] {1} := by
  refine ⟨⟨by simp,by simp⟩, singleton_subset_iff.mpr (one_mem_pow one),?_,?_,
    by simp,by simp⟩
  · intro V v Y _
    rw [mem_singleton.mp v,ce_one]
    positivity
  · intro V v Y _
    rw [mem_singleton.mp v,ce_one]
    positivity

theorem single (v : V ∈ D) (a : Meets A U σ) (b : Meets A V ξ)
    (h : η < ce U V) (xp : 0 ≤ ξ) (tr : τ ≤ ρ) :
    Batch D A η ρ ξ σ τ 1 [(U,V)] {V} := by
  refine ⟨⟨?_, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact h
  · simpa only [pow_one,singleton_subset_iff] using v
  · intro Z z
    rw [mem_singleton.mp z,Nat.cast_one,one_mul]
    exact b
  · intro Z z W w
    simpa only [mem_singleton.mp z,mem_singleton.mp w,ce,ud,sub_self,norm_zero,Nat.cast_one,
      one_mul] using xp
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact a
  · intro W h w hw
    rw [List.mem_singleton.mp hw]
    exact (h _ (mem_singleton_self _)).trans tr

theorem append (f : Batch D A η ρ ξ σ τ d l P)
    (g : Batch D (A ∪ P) η ρ ξ σ τ d s Q)
    (sd : σ ≤ τ) (xp : 0 ≤ ξ) (dp : 1 ≤ d) :
    Batch D A η ρ ξ σ τ d (l ++ s) (P ∪ Q) := by
  have h : (d:ℝ)*ξ ≤ d*(d*ξ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast dp)
  have cross (X : Rot E) (x : X ∈ Q) (Y : Rot E) (y : Y ∈ P) :
      ce X Y ≤ d*(d*ξ) := (g.outside X x Y (mem_union_right A y)).trans h
  refine ⟨⟨?_,?_⟩,union_subset f.words g.words,?_,?_,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (f.chain.large v) (g.chain.large v)
  · rw [List.pairwise_append]
    refine ⟨f.chain.cross,g.chain.cross,?_⟩
    intro v hv w hw
    exact f.decode w.1 (fun Y y => (g.old _ hw _ (mem_union_right A y)).trans sd) v hv
  · intro X x Y y
    rcases mem_union.mp x with x|x
    · exact f.outside _ x _ y
    · exact g.outside _ x _ (mem_union_left P y)
  · intro X x Y y
    rcases mem_union.mp x with x|x <;> rcases mem_union.mp y with y|y
    · exact f.within X x Y y
    · rw [ce.symm]; exact cross Y y X x
    · exact cross X x Y y
    · exact g.within X x Y y
  · intro v hv X x
    rcases List.mem_append.mp hv with a|a
    · exact f.old v a X x
    · exact g.old v a X (mem_union_left P x)
  · intro W w v hv
    rcases List.mem_append.mp hv with a|a
    · exact f.decode W (fun Y y => w _ (mem_union_left Q y)) v a
    · exact g.decode W (fun Y y => w _ (mem_union_right P y)) v a

theorem grow (p : P ⊆ D^d) (one : 1 ∈ D) (s : k ≤ m) :
    P^k ⊆ D^(d*m) := by
  rw [pow_mul]
  exact (pow_subset_pow_left p).trans (pow_subset_pow_right (one_mem_pow one) s)

theorem ce_words (w : W ∈ P^k) (h : ∀ Z ∈ P, ce Z U ≤ ε)
    (non : 0 ≤ ε) (s : k ≤ m) :
    ce W U ≤ m*ε := by
  have a := word_error (rep := MonoidHom.id (Rot E)) (X := U) h w
  exact a.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s) non)

theorem promote (f : Batch D A η ρ ξ σ τ d l P)
    (sub : Q ⊆ P^k) (one : 1 ∈ D) (s : k ≤ m) (xp : 0 ≤ ξ)
    (test : Detects Q P ε τ) :
    Batch D A η ρ ξ σ ε (d*m) l Q := by
  refine ⟨f.chain,subset_trans sub (grow f.words one s),?_,?_,f.old,?_⟩
  · intro V v W w
    exact (ce_words (sub v) (fun Z z => f.outside Z z W w) (by positivity) s).trans_eq
      (by push_cast; ring)
  · intro V v W w
    have a (Z : Rot E) (z : Z ∈ P) : ce Z W ≤ m*(d*(d*ξ)) := by
      rw [ce.symm]
      exact ce_words (sub w) (fun Y y => f.within Y y Z z) (by positivity) s
    exact (ce_words (sub v) a (by positivity) s).trans_eq (by push_cast; ring)
  · intro V v
    apply f.decode
    intro W w
    rw [ce.symm]
    exact test V (fun Z z => (ce.symm _ _).trans_le (v Z z)) W w

end Batch
end BGT.Gap.Power.Rotations.ShortProbes
