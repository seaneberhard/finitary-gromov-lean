/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoverMargin

/-! Telescope exactly t^86230 steps. The endpoint bound equals the product of the allowable factors, so a strict excess at every step is impossible. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 600001 ≤ t}

theorem telescope_card {f : ℕ → ℕ} {N A : ℕ} (p : 0 < N) (start : 1 ≤ f 0)
    (stop : f N ≤ 2^(A*N)) : ∃ j < N, f (j+1) ≤ 2^A*f j := by
  by_contra! h
  have g (i : ℕ) (l : i ≤ N) : 2^(A*i) ≤ f i ∧ (0 < i → 2^(A*i) < f i) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have b := (Nat.mul_le_mul_left (2^A) (ih (by omega)).1).trans_lt (h i l)
      rw [Nat.mul_succ,Nat.add_comm,pow_add]
      exact ⟨b.le,fun _ => b⟩
  exact (g N le_rfl).2 p |>.not_ge stop

theorem Design.net_bound (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^86230)
    (a : Finset (Rot E)) (net : Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a) :
    a.card ≤ 2^(finrank ℝ E*t^213777*t^86230) := by
  rw [mul_assoc,← pow_add]
  have h : t^537004 ≤ finrank ℝ E*t^(213777+86230) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ p.rank)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
  refine p.cap _ (orbit_limit big d.length step) a net.subset ?_
  intro U u V v ne
  exact (width_margin big p.index p.stage d.error step).trans_lt
    ((net.apart U u V v ne).trans_le (separation_le U V))

theorem Design.variable_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {w e k : ℕ} (rank : t^e ≤ finrank ℝ E) (fee : 537004 ≤ e+k+w)
    (z : ℕ) (room : z+t^w ≤ t^86230) :
    ∃ j, z ≤ j ∧ j < z+t^w ∧ ∃ a c : Finset (Rot E),
      Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (resolution t (j+1)) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  have u (j : ℕ) := rot_net ((relatives s₀ R)^orbitLength t q j)
    (show 0 ≤ resolution t j from (dyadic_pos _ _).le)
  choose f hf using u
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have h : t^537004 ≤ finrank ℝ E*t^k*t^w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rank))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) fee
  have cost : (f (z+t^w)).card ≤ 2^(finrank ℝ E*t^k*t^w) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
    refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
    intro U x V y uv
    exact (width_margin big p.index p.stage d.error room).trans_lt
      (((hf _).apart U x V y uv).trans_le (separation_le U V))
  obtain ⟨m,l,w⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^w) (A := finrank ℝ E*t^k) (pow_pos (by omega) _) (by simpa using ne) cost
  refine ⟨z+m,by omega,by omega,f (z+m),f (z+m+1),hf _,by rw [← orbit_succ]; exact hf _,?_⟩
  rwa [add_assoc]

theorem Design.window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {w : ℕ} (fee : 537004 ≤ 236998+213777+w)
    (z : ℕ) (room : z+t^w ≤ t^86230) :
    ∃ j, z ≤ j ∧ j < z+t^w ∧ ∃ a c : Finset (Rot E),
      Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (resolution t (j+1)) c ∧
      c.card ≤ 2^(finrank ℝ E*t^213777)*a.card :=
  d.variable_window p p.rank fee z room

theorem Design.plateau (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ∃ j < t^86230, ∃ a c : Finset (Rot E),
      Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (resolution t (j+1)) c ∧
      c.card ≤ 2^(finrank ℝ E*t^213777)*a.card := by
  obtain ⟨j,_,h,a,c,g,f,w⟩ := d.window p (w := 86230) (by decide) 0 (by omega)
  rw [zero_add] at h
  exact ⟨j,h,a,c,g,f,w⟩

end Sketch
end BGT.Gap.Power.Rotations
