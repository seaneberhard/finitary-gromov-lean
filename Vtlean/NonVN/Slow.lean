import Vtlean.NonVN.Ascent

/-!
# Slow conjugation via sections of word balls

It suffices to control a single positive iterate. At a doubling scale
we enlarge the radius in steps of twice this iterate. Each failed
three-letter cover contributes an entire disjoint translate.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Extension

open Subgroup
variable {J K N : Subgroup G} {t : G} {S U : Finset G}
variable {r M D : ℕ} {X d R : ℝ}

open scoped Classical

def sectionBall (S : Finset G) (J : Subgroup G) (R : ℝ) := inside (ball S R) J

@[simp] theorem in_section {x : G} : x ∈ sectionBall S J R ↔ x ∈ ball S R ∧ x ∈ J :=
  mem_inside

theorem section_mono {R' : ℝ} (h : R ≤ R') : sectionBall S J R ⊆ sectionBall S J R' :=
  fun _ hx => in_section.mpr ⟨ball_mono h (in_section.mp hx).1,(in_section.mp hx).2⟩

theorem section_one : 1 ∈ sectionBall S J R := in_section.mpr ⟨one_ball _ _,J.one_mem⟩

theorem section_mul {R' : ℝ} (h : 0 ≤ R) (h' : 0 ≤ R') :
    sectionBall S J R * sectionBall S J R' ⊆ sectionBall S J (R+R') := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
  obtain ⟨ha,hA⟩ := in_section.mp ha
  obtain ⟨hb,hB⟩ := in_section.mp hb
  exact in_section.mpr ⟨mem_ball_mul h h' ha hb,J.mul_mem hA hB⟩

/-- Failure of the three-letter cover forces one more disjoint translate. -/
theorem section_step {A B F : Finset G} (ha : F ⊆ A) (hb : A ⊆ B)
    (hbad : ¬B ⊆ ball A 3) : (A*F).card + F.card ≤ (B*F).card := by
  obtain ⟨x,hx,hout⟩ := Finset.not_subset.mp hbad
  have hd : Disjoint (A*F) (F.image (x*·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,ha',b,hb',he⟩ := Finset.mem_mul.mp hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz'
    apply hout
    have hm : a*b*c⁻¹ ∈ ball A (1+1+1) :=
      mem_ball_mul (by norm_num) zero_le_one
        (mem_ball_mul zero_le_one zero_le_one (subset_ball le_rfl ha')
          (subset_ball le_rfl (ha hb'))) (mem_ball_inv (subset_ball le_rfl (ha hc)))
    rw [he,mul_inv_cancel_right] at hm
    norm_num at hm
    exact hm
  have hu : A*F ∪ F.image (x*·) ⊆ B*F := by
    apply Finset.union_subset (Finset.mul_subset_mul hb le_rfl)
    exact Finset.image_subset_iff.mpr (fun y hy => Finset.mem_mul.mpr ⟨x,hx,y,hy,rfl⟩)
  have hn := Finset.card_le_card hu
  rwa [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (mul_right_injective x)] at hn

theorem narrow_cover (hR : 1 ≤ R) (hm : (D:ℝ)*M ≤ R)
    (hd : (sectionBall S J (4*R)).card ≤ D*(sectionBall S J R).card) :
    ∃ Y : ℝ, R ≤ Y ∧ sectionBall S J (Y + 2*M) ⊆ ball (sectionBall S J Y) 3 := by
  by_contra! hbad
  let A := fun i : ℕ => sectionBall S J (R+2*i*M)
  let F := sectionBall S J R
  have hA (i : ℕ) : F ⊆ A i := section_mono (le_add_of_nonneg_right (by positivity))
  have hin (i : ℕ) : A i ⊆ A (i+1) := by
    apply section_mono
    rw [Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) M]
  have hl (i : ℕ) : (i+1)*F.card ≤ (A i*F).card := by
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      apply Finset.card_le_card
      exact fun x hx => Finset.mem_mul.mpr ⟨1,hA _ section_one,x,hx,one_mul _⟩
    | succ i ih =>
      rw [add_mul,one_mul]
      apply le_trans (Nat.add_le_add_right ih _) (section_step (hA i) (hin i) ?_)
      unfold A
      rw [Nat.cast_succ,show R+2*((i:ℝ)+1)*M = R+2*i*M+2*M by ring]
      exact hbad _ (le_add_of_nonneg_right (by positivity))
  have hs : A D*F ⊆ sectionBall S J (4*R) := by
    have hr : 0 ≤ R := by linarith
    exact (section_mul (by positivity) hr).trans (section_mono (by linarith))
  have hi := (hl D).trans ((Finset.card_le_card hs).trans hd)
  have hp : 0 < F.card := Finset.card_pos.mpr ⟨1,section_one⟩
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) hp).not_ge hi

theorem doubling {n : ℕ} (hR : 1 ≤ R) (hm : (D:ℝ)*M ≤ R)
    (hx : (4:ℝ)^n*R ≤ X) (hs : (ball S X).card < D^n) (J : Subgroup G) :
    ∃ Y : ℝ, 1 ≤ Y ∧ sectionBall S J (Y + 2*M) ⊆ ball (sectionBall S J Y) 3 := by
  have hr (i : ℕ) : R ≤ (4:ℝ)^i * R :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  suffices ∃ i : ℕ, (sectionBall S J (4*(4^i*R))).card ≤ D*(sectionBall S J (4^i*R)).card by
    obtain ⟨i,hi⟩ := this
    obtain ⟨Y,hy,hh⟩ := narrow_cover (hR.trans (hr i)) (hm.trans (hr i)) hi
    exact ⟨Y,(hR.trans (hr i)).trans hy,hh⟩
  by_contra! h
  have hb (i : ℕ) : D^i ≤ (sectionBall S J (4^i*R)).card := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact Finset.card_pos.mpr ⟨1,section_one⟩
    | succ i ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left D ih).trans (h i).le
  exact hs.not_ge ((hb n).trans (Finset.card_le_card
    (fun _ h => ball_mono hx (in_section.mp h).1)))

/-- An absolute slope condition gives an iterate of length 13^r. -/
theorem calibrated_cover (hd : 1 ≤ d) (hx : 1 ≤ X) (hl : 200*(d+r) ≤ log X)
    (hv : ((ball S X).card:ℝ) ≤ X^d) (J : Subgroup G) :
    ∃ Y : ℝ, 1 ≤ Y ∧ sectionBall S J (Y + 2*↑(13^r:ℕ)) ⊆ ball (sectionBall S J Y) 3 := by
  let n := ⌊log X/8⌋₊
  let D := ⌈exp (20*d)⌉₊
  let R := exp (30*(d+r))
  have hp : 0 < X := by linarith
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hb : 200 ≤ log X := by linarith
  have hn : (n:ℝ) ≤ log X/8 := Nat.floor_le (by linarith)
  have hn' : log X/10 ≤ (n:ℝ) := by
    unfold n
    linarith [Nat.lt_floor_add_one (log X/8)]
  have hD : exp (20*d) ≤ D := Nat.le_ceil _
  have hD' : (D:ℝ) ≤ exp (21*d) := by
    have h₂ : 2 ≤ exp d := by linarith [Real.add_one_le_exp d]
    rw [show 21*d = 20*d+d by ring,exp_add]
    exact le_trans (Nat.ceil_lt_add_one (exp_pos (20*d)).le).le
      (by nlinarith [Real.add_one_le_exp (20*d)])
  have hR : 1 ≤ R := Real.one_le_exp (by linarith)
  refine doubling (X:=X) (M:=13^r) (D:=D) (n:=n) hR ?_ ?_ ?_ J
  · push_cast
    have h13 : 13 ≤ exp 12 := by linarith [Real.add_one_le_exp 12]
    refine (mul_le_mul hD' (pow_le_pow_left₀ (by norm_num) h13 r)
      (by positivity) (exp_pos _).le).trans ?_
    rw [←exp_nat_mul,←exp_add]
    exact exp_le_exp.mpr (by linarith)
  · have h4 : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h4 n) (by linarith :
      0 ≤ R)).trans
    unfold R
    rw [←exp_nat_mul,←exp_add,←Real.le_log_iff_exp_le hp]
    linarith
  · have he : X^d < (D:ℝ)^n := by
      refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hD n)
      rw [←exp_nat_mul, Real.rpow_def_of_pos hp, exp_lt_exp]
      nlinarith
    exact_mod_cast hv.trans_lt he

/-- The embedding does not require a decidable word problem on the subgroup. -/
structure Slow (J : Subgroup G) (t : G) (M : ℕ) (S : Finset G) : Prop where
  gen : closure (S:Set G) = J
  normalizes : t ∈ normalizer (J:Set G)
  positive : 0 < M
  step : ∀ x ∈ S, t^M*x*(t^M)⁻¹ ∈ ball S 3

theorem slow (ht : t ∈ normalizer (J:Set G)) (hU : closure (U:Set G) = J)
    (hd : 1 ≤ d) (hx : 1 ≤ X) (hl : 200*(d+r) ≤ log X)
    (hv : ((ball (extend U t) X).card:ℝ) ≤ X^d) :
    ∃ W, Slow J t (13^r) W := by
  obtain ⟨Y,hY,he⟩ := calibrated_cover hd hx hl hv J
  have hu : U ⊆ sectionBall (extend U t) J Y := by
    intro u hu
    apply in_section.mpr
    refine ⟨subset_ball hY ?_,hU ▸ subset_closure hu⟩
    simp [extend,hu]
  refine ⟨sectionBall (extend U t) J Y,?_,ht,by positivity,?_⟩
  · exact le_antisymm ((closure_le _).mpr fun _ h => (in_section.mp h).2)
      (hU.ge.trans (closure_mono (Finset.coe_subset.mpr hu)))
  · intro x hx
    obtain ⟨hx,hx'⟩ := in_section.mp hx
    have ht' : t ∈ ball (extend U t) 1 := subset_ball le_rfl (by simp [extend])
    have hm := mem_ball_pow (n:=13^r) zero_le_one ht'
    rw [mul_one] at hm
    apply he
    apply in_section.mpr
    refine ⟨?_,(mem_normalizer_iff.mp ((normalizer (J:Set G)).pow_mem ht _) x).mp hx'⟩
    have hy : 0 ≤ Y := by linarith
    exact ball_mono (by linarith)
      (mem_ball_mul (by positivity) (Nat.cast_nonneg _)
        (mem_ball_mul (Nat.cast_nonneg _) hy hm hx) (mem_ball_inv hm))

theorem Slow.iterate (h : Slow J t M S) (n : ℕ) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    t^(M*n)*x*(t^(M*n))⁻¹ ∈ ball S (3^n*R) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hi := transport (S:=S) (T:=S) (MulAut.conj (t^M)).toMonoidHom
      (by norm_num : (0:ℝ) ≤ 3) (by positivity) h.step ih
    rw [Nat.mul_succ,add_comm (M*n),pow_add t,pow_succ' (3:ℝ),mul_assoc (3:ℝ)]
    change t^M*(t^(M*n)*x*(t^(M*n))⁻¹)*(t^M)⁻¹ ∈ _ at hi
    simpa only [mul_inv_rev,mul_assoc] using hi

theorem exists_word {x : G} (hx : x ∈ closure (S:Set G)) :
    ∃ m : ℕ, x ∈ ball S m := by
  induction hx using Subgroup.closure_induction with
  | one => exact ⟨0,one_ball _ _⟩
  | mem x hx => exact ⟨1,subset_ball (by norm_num) hx⟩
  | inv x _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,mem_ball_inv h⟩
  | mul x y _ _ ih ih' =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := ih'
    exact ⟨m+n,by rw [Nat.cast_add]; exact mem_ball_mul (by positivity) (by positivity) hm hn⟩

theorem Slow.orbit (h : Slow J t M S) {x : G} (hx : x ∈ J) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, t^n*x*(t^n)⁻¹ ∈ ball S (3^(n/M)*R) := by
  have hw (i : ℕ) : ∃ m : ℕ, t^i*x*(t^i)⁻¹ ∈ ball S m := by
    apply exists_word
    rw [h.gen]
    exact (mem_normalizer_iff.mp ((normalizer (J:Set G)).pow_mem h.normalizes i) x).mp hx
  choose m hm using hw
  let R : ℝ := ↑((Finset.range M).sup m)
  refine ⟨R,Nat.cast_nonneg _,?_⟩
  intro n
  have hi : (m (n%M):ℝ) ≤ R :=
    Nat.cast_le.mpr (Finset.le_sup (f:=m) (Finset.mem_range.mpr (Nat.mod_lt _ h.positive)))
  have he := h.iterate (n/M) (show 0 ≤ R from Nat.cast_nonneg _) (ball_mono hi (hm (n%M)))
  have hn := Nat.div_add_mod n M
  conv_rhs =>
    rw [←hn,pow_add t]
  simpa only [mul_inv_rev,mul_assoc] using he

end Extension

end Vtlean.NonVN
