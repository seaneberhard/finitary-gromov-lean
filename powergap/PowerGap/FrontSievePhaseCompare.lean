/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhasePack

/-! A successful comparison or a witness whose tests persist with any choice of probes. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {M : ℕ}

structure Cloud (D : Gauge G) (η : ℝ) (A : Finset G) (l H : ℕ) (U : Finset G) : Prop where
  reach : Reach A l U
  sep : Apart D η U
  size : 2^H ≤ U.card

theorem Cloud.relax (u : Cloud D η A l H U) (lo : h ≤ H) (hi : l ≤ k) :
    Cloud D η A k h U :=
  ⟨u.reach.mono hi, u.sep, (Nat.pow_le_pow_right (by decide) lo).trans u.size⟩

theorem Cloud.pos (u : Cloud D η A l H U) : 0 < U.card :=
  (pow_pos (by decide) _).trans_le u.size

/-- Upon failure, the next source may depend on the probes chosen from the witness. -/
def Failed (D : Gauge G) (η : ℝ) (A : Finset G) (l J H : ℕ) : Prop :=
  ∃ U, Cloud D η A l H U ∧ ∀ P : Fin J → U, ∃ W, Cloud D η A l H W ∧
    ∀ i, ∀ y ∈ W, D.err (P i) y ≤ 2*η

theorem Failed.grow (v : Failed D η A l J H) (bound : l ≤ k) :
    Failed D η A k J H := by
  obtain ⟨U,u,r⟩ := v
  refine ⟨U,u.relax le_rfl bound,?_⟩
  intro P
  obtain ⟨W,w,q⟩ := r P
  exact ⟨W,w.relax le_rfl bound,q⟩

theorem bits (j : 0 < J) (p : H ≤ h) (b : M ≤ 2^h) :
    2^H * M^J ≤ 2^(2*J*h) := by
  have w : h ≤ J*h := Nat.le_mul_of_pos_left _ j
  calc
    _ ≤ 2^H * (2^h)^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = 2^(H+J*h) := by rw [pow_add,mul_comm J h,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [mul_assoc]; omega)

theorem test_step (e : 0 ≤ η) (j : 0 < J) (p : H ≤ h)
    (u : Cloud D η A l H U) (v : Cloud D η A l (2*J*h) V) :
    Failed D η A (l+1) J H ∨
    ∃ W, Cloud D η A (l+1) h W ∧
      ∀ w ∈ W, ∃ y ∈ V, ∃ x ∈ U, bracket y x = w := by
  classical
  let S := V.biUnion fun y => U.image fun x => bracket y x
  obtain ⟨W,ws,sep,cov⟩ := packing D η e S
  by_cases b : 2^h ≤ W.card
  · right
    have support : ∀ w ∈ W, ∃ y ∈ V, ∃ x ∈ U, bracket y x = w := by
      intro w hw
      obtain ⟨y,hy,z⟩ := mem_biUnion.mp (ws hw)
      exact ⟨y,hy,mem_image.mp z⟩
    refine ⟨W,⟨?_,sep,b⟩,support⟩
    intro w hw
    obtain ⟨y,hy,x,hx,rfl⟩ := support w hw
    exact (v.reach y hy).comm (u.reach x hx)
  left
  refine ⟨U,u.relax le_rfl (Nat.le_succ _),?_⟩
  intro P
  let R := fun y : G => fun f : Fin J → W => ∀ i, D.d (bracket y (P i)) (f i) ≤ η
  have full : ∀ y ∈ V, ∃ f, R y f := by
    intro y hy
    have found (i : Fin J) : ∃ w : W, D.d (bracket y (P i)) w ≤ η := by
      obtain ⟨z,hz,q⟩ := cov (bracket y (P i)) (mem_biUnion.mpr
        ⟨y,hy,mem_image.mpr ⟨(P i).val,(P i).property,rfl⟩⟩)
      exact ⟨⟨z,hz⟩,q⟩
    choose f hf using found
    exact ⟨f,hf⟩
  have pay : 2^H*Fintype.card (Fin J → W) ≤ V.card := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact (bits j p (le_of_not_ge b)).trans v.size
  obtain ⟨T,tv,ts,f,tf⟩ := shared R full v.pos (by positivity) pay
  obtain ⟨Z,dep,apart,size,z⟩ := translate (v.sep.sub tv) (v.reach.sub tv)
    ((pow_pos (by decide) _).trans_le ts)
  refine ⟨Z,⟨dep,apart,size.symm ▸ ts⟩,?_⟩
  intro i w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := z w hw
  rw [D.records,two_mul]
  refine (D.triangle _ (f i) _).trans (add_le_add (tf x hx i) ?_)
  rw [D.symm]
  exact tf y hy i

end Phases
end Growth.Sieve
