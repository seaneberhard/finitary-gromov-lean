/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearLongWidth
public import PowerGap.CapSpan
public import PowerGap.NearLongSelect
public import PowerGap.NearLongOrbitExclusion
public import PowerGap.SmallInitial

/-! Exclude a small surviving block using a second rank selection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t u v d i j q : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s y : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {ρ : ℝ}
variable [DecidableEq (Rot F)]
variable {big : 6000001 ≤ t} {r : ℕ}

theorem intermediate_seed (a : SecondBlock big i r ρ s A)
    (bits : 2^(2*(finrank ℝ F*t^1515690)) ≤ price s A ρ) (b : 6000001 ≤ v)
    (le : v^768199 ≤ t^1515690) :
    2^(finrank ℝ F*v^768199) ≤ price s A ((NearLong.outer b).ρ 0) := by
  have f : (NearLong.outer b).ρ 0 ≤ ρ := by
    apply le_trans _ a.wide
    change widthAt (v^950001) 4 0 ≤ _
    simp only [widthAt,Nat.cast_zero,zero_div,sub_zero,le_refl]
  refine le_trans ?_ (bits.trans ?_)
  · exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ le).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨g,card,col⟩ := realization s (fun x => op (A x)) ((NearLong.outer b).ρ 0)
  exact cells.bound ⟨g,card,fun x h y h' ne eq => (col x h y h' ne eq).trans f⟩

theorem intermediate_case (a : SecondBlock big i r ρ s A)
    (base : divisorBase ≤ t) (buffer : i+t^725041 < stageCount t)
    (rank : t^1515690 ≤ finrank ℝ F)
    (bits : 2^(2*(finrank ℝ F*t^1515690)) ≤ price s A ρ) : t^1874380 < finrank ℝ F := by
  by_contra! dim
  have b : 0 < t := by omega
  obtain ⟨v,l,x,y⟩ := Fractional.round (T:=t) (D:=950001) (n:=t^1874390)
    (by decide) ((by decide : 2*950001+1 ≤ 6000001).trans big)
      (Nat.pow_le_pow_right b (by decide))
  have upper : v^950001 ≤ t^(1874390+1) := by
    rw [pow_succ' t 1874390]
    exact y.trans (Nat.mul_le_mul_right (t^1874390) (by omega : 2 ≤ t))
  -- The second selection uses the dimension exponent 950001.
  have compare {k n : ℕ} (line : (1874390+1)*k ≤ 950001*n) : v^k ≤ t^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (950001:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm k,mul_comm n,pow_mul v]
    exact (Nat.pow_le_pow_left upper k).trans
      ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right b line))
  have fine {k n : ℕ} (line : k*950001 ≤ 1874390*n) : t^k ≤ v^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (950001:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm n,pow_mul v]
    exact (Nat.pow_le_pow_right b line).trans
      ((pow_mul t 1874390 n).le.trans (Nat.pow_le_pow_left x n))
  have price : v^768199 ≤ t^1515690 :=
    compare (by decide)
  have short : v^751963 ≤ t^1483655 :=
    compare (by decide)
  have span : v^751963+2 ≤ t^1506575 := by
    have n : 1 ≤ t^1483655 := one_le_pow₀ b
    refine le_trans ?_ (Nat.pow_le_pow_right b (by decide : 1483655+1 ≤ 1506575))
    rw [pow_succ' t 1483655]
    exact (by omega : v^751963+2 ≤ 3*t^1483655).trans
      (Nat.mul_le_mul_right _ (by omega))
  have high : t^4506604 ≤ v^2284092 := fine (by decide)
  have below : finrank ℝ F ≤ v^950001 :=
    dim.trans ((Nat.pow_le_pow_right b (by decide : 1874380 ≤ 1874390)).trans x)
  have low : NearLong.Sketch.primeCutoff ≤ primeCutoff := by
    rw [NearLong.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : NearLong.Sketch.divisorBase ≤ divisorBase := by
    rw [NearLong.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) low) _
  obtain ⟨q,qp,_,bad⟩ := intermediate_select (big.trans l) (price.trans rank) below
    (NearLong.no_ready (m:=v^950001) (big.trans l) (start.trans (base.trans l))
    (fun z => NearLong.Sketch.no_design v (NearLong.Sketch.design_block z)))
    (intermediate_seed a bits (big.trans l) price)
  exact bad (intermediate_saved big buffer a.control qp (cap_span bad span) short high)

end Sketch
end BGT.Gap.Power.Rotations
