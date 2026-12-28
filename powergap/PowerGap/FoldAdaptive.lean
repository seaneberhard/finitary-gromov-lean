/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldTimes
public import PowerGap.LocalAlphabets
public import PowerGap.LocalNet

/-! Short adaptive commutation tests with a bounded total loss of records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

open scoped commutatorElement
variable [FiniteDimensional ℝ E] {B H L j N : ℕ} {t : ℕ → ℕ}
variable {I : Type} {S : Finset I} {R : I → Rot E}

/-- The record cost is multiplicative over at most H m probes.
The relative alphabet of the resulting cell centralizes the portion of
D which can still be written in L letters from that alphabet. -/
theorem adaptive (sch : Schedule n B H k m t ρ (L*σ) σ) (dim : finrank ℝ E ≤ n)
    (one : 1 ∈ D) (rp : 0 ≤ ρ) (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (room : 2*((B^H:ℕ):ℝ)*ρ + 2*((2:ℝ)^j)⁻¹ ≤ η)
    (ne : S.Nonempty) (np : 1 ≤ N)
    (record : ∀ Y ∈ D^(m^H), ∀ v ⊆ S, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,Y⁆) σ) :
    ∃ b, Shrink S b (N^(H*m)) ∧
      ∀ U ∈ relatives b R, ∀ V ∈ D, V ∈ (relatives b R)^L → ce U V ≤ η := by
  obtain ⟨Q,sub,c,no⟩ := termination sch dim one rp enough room
  obtain ⟨b,u,r⟩ := shrink_many (t := Q) ne (fun Y i => ⁅R i,Y⁆)
    (fun Y y => record Y (sub y))
  have x (U : Rot E) (h : U ∈ relatives b R) : Meets Q U σ := by
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack h
    intro W w
    rw [ce.symm, ← ud.probe]
    exact r _ w _ hi _ hj
  refine ⟨b,⟨u.1,u.2.1,u.2.2.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np c))⟩,?_⟩
  intro U u V v y
  by_contra! bad
  refine no ⟨U,V,v,x _ u,?_,bad⟩
  intro W w
  exact word_error (rep := MonoidHom.id (Rot E)) (X := W)
    (fun Z z => x Z z W w) y

end BGT.Gap.Power.Rotations.ShortProbes
