/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldUpgrade

/-! Counting with a price for every increase of accuracy. Adapted from LocalCount and LocalBudget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] {B A t : ℕ}

omit [FiniteDimensional ℝ E] in
theorem costly_count (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : Improves C f a₀ h A δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k ≤ h, f k 1)
    (base : a₀ 0 = 1) (first : ∀ X ∈ C, f 0 X)
    (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f a₀ C h)^p, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) ε)
    (pay : AbelCost E δ ρ B)
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ρ < ud (R i) (R k)) :
    s.card ≤ N^j*(A*M^j)^h*B := by
  obtain ⟨a,small,old⟩ := pr.start ne eq np (unit _ le_rfl) cut
  obtain ⟨b,t,q⟩ := costly_descent pr mc mp pos fit gap sh w next
    (fun i hi => unit i hi.le) small.2.1 ((rel_sub small.1).trans eq.subset) old le_rfl
  rw [Nat.sub_self] at q
  have p := small.trans t
  have sub : relatives b R ⊆ C := (rel_sub p.1).trans eq.subset
  have g : relatives b R ⊆ localLevel f a₀ (relatives b R) 0 := by
    intro U u
    exact mem_filter.mpr ⟨by rw [base,pow_one];exact u,first _ (sub u)⟩
  obtain ⟨z,v,hz⟩ := Centered.last t.2.1 (q.sub g) pay
  have last := p.trans v
  exact last.2.2.trans ((Nat.mul_le_mul_left _ (hz.single last.1 sep)).trans_eq (Nat.mul_one _))

variable [Nontrivial E]
set_option exponentiation.threshold 25000000
theorem costly_budget (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^14900000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹)
    (gap : Improves C f (fun i => 16^i) (t^2) A (invPower n 116) η)
    (sh : OrbitDecay C f (2^(t^7)) (t^2)) (unit : ∀ k ≤ t^2, f k 1)
    (first : ∀ X ∈ C, f 0 X) (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f (fun i => 16^i) C (t^2))^((n^6130)^(t^4)),
      ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) (invPower n 120))
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → invPower n 5 < ud (R i) (R k)) :
    s.card ≤ N^(t^4)*A^(t^2)*2^(t^15*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have gain := local_cost_gain big large hi
  have pr := probe_cost_scale (E := E) large dim lo gain (by decide : 116+4 ≤ 990)
  have a := local_probe_size big hi
  have b := local_reach big le_rfl a
  have z := local_meta_small big large hi le_rfl a sm
  have g := (local_power_size big hi (by decide : 643 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))
  have mp : 1 ≤ (n^6130)^(t^4) := by
    have : 0 < n := by omega
    exact Nat.one_le_pow _ _ (by positivity)
  have h := costly_count pr (local_meta_bound large dim lo gain z g) mp (by positivity)
    b.2 gap sh (fun i e => local_ceil big e.le) (fun _ _ => Sketch.local_step _) unit
    rfl first ne eq np cut (local_last_bound large dim g) sep
  rw [mul_pow, ← Nat.mul_assoc, Nat.mul_assoc _ _ (2^_)] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_charge big _))

end ShortProbes
end BGT.Gap.Power.Rotations
