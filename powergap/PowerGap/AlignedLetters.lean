/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceAlternative

/-! Use an initial angular cluster, then record just the complex trace of the square. Apply the determinant test inside that cell. -/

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

set_option exponentiation.threshold 1600000
variable {t n d : ℕ}

open TensorProduct
variable [DecidableEq (Rot E)] {D : Finset (Rot E)}
  {i h q : ℕ} {big : 600001 ≤ t} {I : Type} [Finite I]
  {s₀ : Finset I} {R : I → Rot E} {law : Law E} {Q : Submodule ℝ E}

theorem Ready.aligned_cell (p : Ready big i h s₀ R J K)
    (bad : ¬ TraceStart t J (relatives s₀ R)) :
    ∃ s ⊆ s₀, s.Nonempty ∧ ∃ base ∈ s₀,
      price s₀ R ((weak big).ρ 0) ≤
        2^(finrank ℝ E*t^231596+(t^4+3)*2)*price s R ((weak big).ρ 0) ∧
      (∀ l ∈ s, PhaseClose J ((R base)⁻¹*R l) (invPower t 35310)) ∧
      (∀ l ∈ s, ∀ m ∈ s,
        ‖rotTrace J (((R base)⁻¹*R m)*((R base)⁻¹*R m)) -
          rotTrace J (((R base)⁻¹*R l)*((R base)⁻¹*R l))‖ ≤ invPower t 35310) := by
  let := Ready.nontrivial p
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^463199)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  have dp : 0 < finrank ℝ E := finrank_pos
  have d : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^300000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ p.dim
  obtain ⟨b,sub,j,hj,c,g⟩ := angle_cluster big p.dim dp d (s := s₀) (f := fun x => frame (op (R x)))
    (fun x _ => frame_unit (R x)) ne (fun x => op (R x)) ((weak big).ρ 0)
  have bn : b.Nonempty := by
    have u := (by positivity : 0 < (2:ℕ)^(t^463199)).trans_le
      ((p.size.trans c).trans (Nat.mul_le_mul_left _ (cost_le_card _ _ _)))
    exact card_pos.mp (Nat.pos_of_mul_pos_left u)
  let A l := (R j)⁻¹*R l
  let B l := rotTrace J (A l*A l)
  have fee := unit_family_cost b B (fun _ _ => rotTrace_bound p.units _) (t^4)
  rw [Complex.finrank_real_complex] at fee
  obtain ⟨s,sb,ns,w,f⟩ := select_data bn (by positivity) fee
    (fun x => op (R x)) ((weak big).ρ 0)
  refine ⟨s,sb.trans sub,ns,j,hj,?_,?_,?_⟩
  · rw [pow_add,mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ w)
  · intro l hl
    have a := g l (sb hl)
    rw [frame_pair] at a
    have m : A l ∈ relatives s₀ R :=
      mem_image.mpr ⟨(j,l),mem_product.mpr ⟨hj,sub (sb hl)⟩,rfl⟩
    exact phase_bad big p.units (Ready.has_one p) bad m
      ((invPower_mono big (by decide : 34204 ≤ 34223)).trans (a.trans (le_abs_self _)))
  intro l hl m hm
  exact (f m hm l hl).trans ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
    (polynomial_le_tower big (by decide) _ (by decide)))

set_option maxHeartbeats 650000 in
theorem Ready.concentrated_cell (p : Ready big i h s₀ R J K)
    (bad : ¬ TraceStart t J (relatives s₀ R)) :
    ∃ s ⊆ s₀, ∃ l ∈ s₀,
      price s₀ R ((weak big).ρ 0) ≤
        2^(finrank ℝ E*t^231596+(t^4+3)*2+finrank ℝ E*t^231591)*price s R ((weak big).ρ 0) ∧
      ∀ m ∈ s, 1-bias J ((R l)⁻¹*R m) ≤ invPower t 70620 := by
  let := Ready.nontrivial p
  obtain ⟨b,sub,ne,j,hj,w,u,g⟩ := Ready.aligned_cell p bad
  let A l := (R j)⁻¹*R l
  have dp : 0 < finrank ℝ E := finrank_pos
  have d : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^300000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ p.dim
  obtain ⟨r,rb,l,hl,c,e⟩ := joint_cluster (f := fun x => frame (op (A x)))
    (g := fun x => blade (A x)) (i := 34207) (j := 231587) big dp p.dim d blade_dim
    (by decide) (by decide) (by decide) (fun x _ => frame_unit _) (fun x _ => blade_unit _)
    ne (fun x => op (R x)) ((weak big).ρ 0)
  refine ⟨r,rb.trans sub,l,sub hl,?_,?_⟩
  · rw [pow_add,mul_assoc]
    exact w.trans (Nat.mul_le_mul_left _ c)
  intro m hm
  have a : (A l)⁻¹*A m = (R l)⁻¹*R m := by unfold A; group
  have mem : (A l)⁻¹*A m ∈ relatives s₀ R := by
    rw [a]
    exact mem_image.mpr ⟨(l,m),mem_product.mpr ⟨sub hl,sub (rb hm)⟩,rfl⟩
  have central (x : I) (hx : x ∈ b) : Commute J (op (A x)) := by
    have v : A x ∈ relatives s₀ R :=
      mem_image.mpr ⟨(j,x),mem_product.mpr ⟨hj,sub hx⟩,rfl⟩
    exact word_central p.left (q := 1) (by simpa using v)
  have ev := e m hm
  have small : |⟪frame (op (A l)),frame (op (A m))⟫| ≤ 1 :=
    (abs_real_inner_le_norm (frame (op (A l))) (frame (op (A m)))).trans (by rw [frame_unit,frame_unit,mul_one])
  have y : |⟪blade (A l),blade (A m)⟫| ≤ 1 :=
    (abs_real_inner_le_norm (blade (A l)) (blade (A m))).trans (by rw [blade_unit,blade_unit,mul_one])
  have tp : 0 < t := by omega
  have low := score_first (k := finrank ℝ E*t^231587) (by positivity) y ev
  rw [frame_pair] at low
  rw [← a]
  exact phase_decides big p.units (Ready.has_one p) bad (central _ hl) (central _ (rb hm))
    (u _ hl) (u _ (rb hm)) (g l hl m (rb hm)) mem low
    (score_second (i := 34207) (z := 268) big dp (by decide) small ev)

theorem alignment_cost (big : 600001 ≤ t) (dp : 0 < d) :
    d*t^231596+(t^4+3)*2+d*t^231591+(32+40*(t^231595*d)) < d*t^231599 := by
  have a := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 231591 ≤ 231596)
  have b := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 231595 ≤ 231596)
  have c := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 231596)
  have h : t^4 ≤ d*t^231596 := c.trans (Nat.le_mul_of_pos_left _ dp)
  have e := Nat.mul_le_mul_left d a
  have f := Nat.mul_le_mul_left d b
  have p : 0 < d*t^231596 := Nat.mul_pos dp (pow_pos (by omega) _)
  have j : t^231596 * 100 ≤ t^231599 :=
    (Nat.mul_le_mul_left _ (by omega : 100 ≤ t)).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have g := Nat.mul_le_mul_left d j
  rw [← mul_assoc] at g
  rw [mul_comm (t^231595)]
  omega

theorem trace_choice (p : Ready big i h s₀ R J K) :
    TraceStart t J (relatives s₀ R) := by
  let := Ready.nontrivial p
  by_contra bad
  obtain ⟨b,_,j,_,c,e⟩ := Ready.concentrated_cell p bad
  have f := near_scalar_price (u := 68410) big p.dim p.units (R j) (R := R) (a := b)
    (fun l hl => (e l hl).trans (invPower_mono big (by decide)))
  have a := (p.bits.trans c).trans (Nat.mul_le_mul_left _ f)
  rw [← pow_add] at a
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (alignment_cost big finrank_pos)).not_ge a

end Sketch
end BGT.Gap.Power.Rotations
