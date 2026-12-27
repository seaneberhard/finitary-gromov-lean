/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeEnergy

/-! Counting from one restriction. No assumption about the existence of probes is needed. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

open Sample
variable {D : Gauge G} {P : Blocks G B} {s : Finset B} {K z k₀ j m r e : ℕ}
  {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : G → Table I} {a b c : ℝ}

theorem make_tests (h : ℕ) (dyadic : h = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^h)
    (nonneg : 0 ≤ b) (enough : 128*(h:ℝ)^2 ≤ J*b^2) (jp : 0 < J)
    (frame : ∀ x, Born S N x → Frame (X x))
    (err : ∀ x y, Born S N x → Born S N y → D.err x y ≤ 4^N*(2*η) →
      energy (X x) (X y) ≤ b/2*Fintype.card I)
    (U : Finset G) (u : Cloud D η S N H U) :
    ∃ Y : Fin J → U, ∀ V, Cloud D η S N H V →
    (∀ i, ∀ v ∈ V, D.err (Y i) v ≤ 4^N*(2*η)) → Weakly X b U V := by
  let _ : Nonempty ↥U := by
    obtain ⟨x,hx⟩ := card_pos.mp u.pos
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨f,test⟩ := energy_probes (read X U)
    (fun x => frame _ (u.reach _ x.property)) h dyadic dim nonneg enough jp
  refine ⟨f,?_⟩
  intro V v good
  have bnd (y : V) :
      ∑ x, energy (read X U x) (read X V y) ≤ (U.card:ℝ)*(b*Fintype.card I) := by
    rw [← Fintype.card_coe U]
    apply test _ (frame _ (v.reach _ y.property))
    exact fun i => err _ _ (u.reach _ (f i).property) (v.reach _ y.property) (good i y y.property)
  unfold Weakly
  rw [total_energy]
  refine (sum_le_sum (s := univ) (fun y _ => bnd y)).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A fixed normalized local exclusion, even at a small constant, lets us pay for
only one block. All depths count levels of forming differences and commutators.
The depth N can be taken to be t * (1 + 4*(h+z)), for at most 2^h blocks. -/
theorem count (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k₀*a)
    (jk : 0 < j) (scale : (k₀:ℝ) ≤ (j:ℝ)^2*c)
    (cost : 2 * (m * radix k₀ j ^ k₀) < 2^H)
    (dyadic : r = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^r)
    (enough : 128*(r:ℝ)^2 ≤ J*b^2)
    (eta : 0 ≤ η) (pos : 0 < J) (price : K ≤ H)
    (fit : t*stage (h+z) ≤ N) (blocks : s.card ≤ 2^h)
    (frame : ∀ x, Born S N x → Frame (X x))
    (err : ∀ x y, Born S N x → Born S N y → D.err x y ≤ 4^N*(2*η) →
      energy (X x) (X y) ≤ b/2*Fintype.card I)
    (cap : Local D η S N X c m)
    (cover : ∀ U, Reach S N U → Offers P s U K)
    (finish : ∀ U, Reach S N U → Quiet P s U (pulse z) → Tight X c U)
    (sub : A ⊆ S) (sep : Apart D η A) :
    A.card < 2^((2*J)^(2*t)*H) :=
  one_block hc ha hb small many budget jk scale cost eta pos price fit blocks
    (fun x hx => (frame x hx).rows) cap cover finish
    (make_tests r dyadic dim hb enough pos frame err) sub sep

end Phases
end Growth.Sieve
