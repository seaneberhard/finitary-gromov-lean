/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallAverageRows
public import PowerGap.LocalProbeSelect
public import PowerGap.LocalThin
public import PowerGap.LocalNet
public import PowerGap.LocalCentral

/-! Many separated commutators with one test word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
