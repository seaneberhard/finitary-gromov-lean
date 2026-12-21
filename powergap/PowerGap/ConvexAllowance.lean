/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking

/-! The cost of prescribing a subspace can be higher near the root.
The quadratic term in the required number of bits pays for this dependence on dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

variable {n h r w d a b l m H s x y : ℕ}

/-- The second term is proportional to the dimension times the current lower bound on either child. -/
def variablePrice (n h w d r : ℕ) := max w (d*r*h/(4*n^2))

def convexAllowance (n h l d : ℕ) := (2*n*d+n*(d-l)+d*d)*h

def ConvexDense (n h l d s : ℕ) : Prop :=
  2^(convexAllowance n h l d) ≤ s^(4*n^2)

theorem convex_seed (dim : d ≤ m) (top : m ≤ n) (inc : m*h ≤ n*H)
    (count : 2^H ≤ s) : ConvexDense n h l d s := by
  refine le_trans ?_ (Nat.pow_le_pow_left count _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold convexAllowance
  calc
    _ ≤ (2*n*m+n*m+n*m)*h :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ dim)
        (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dim))) (Nat.mul_le_mul (dim.trans top) dim))
    _ = 4*n*(m*h) := by ring
    _ ≤ 4*n*(n*H) := Nat.mul_le_mul_left _ inc
    _ = H*(4*n^2) := by ring

theorem ConvexDense.dense (high : ConvexDense n h l d s) : Dense n h d d s := by
  refine (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [← pow_mul,← pow_mul,show 2*n^2*2=4*n^2 by ring]
  refine le_trans ?_ high
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance convexAllowance
  rw [Nat.sub_self,mul_zero,add_zero,show n*d*h*2=2*n*d*h by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem convex_add (n h : ℕ) (ha : l ≤ a) (hb : l ≤ b) :
    convexAllowance n h l (a+b) =
      convexAllowance n h l a + convexAllowance n h l b + (n*l+2*a*b)*h := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold convexAllowance
  rw [add_assoc l u,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

theorem variable_saving (ha : r ≤ a) (hb : r ≤ b) (room : 4*n*w ≤ l*h) :
    (2^variablePrice n h w (a+b) r)^(4*n^2) ≤ (2:ℕ)^((n*l+2*a*b)*h) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold variablePrice
  rw [max_mul]
  refine max_le ?_ ?_
  · calc
      _ = n*(4*n*w) := by ring
      _ ≤ n*(l*h) := Nat.mul_le_mul_left _ room
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ ?_)
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [add_mul,show 2*a*b=a*b+b*a by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)

theorem ConvexDense.descend (high : ConvexDense n h l (a+b) s)
    (ha : l ≤ a) (hb : l ≤ b) (cover : s ≤ m*(x*y))
    (loss : m^(4*n^2) ≤ 2^((n*l+2*a*b)*h)) :
    ConvexDense n h l a x ∨ ConvexDense n h l b y := by
  have eq := high.trans (Nat.pow_le_pow_left cover (4*n^2))
  rw [convex_add _ _ ha hb,pow_add,pow_add,mul_pow,mul_pow] at eq
  have q : 2^(convexAllowance n h l a)*2^(convexAllowance n h l b) ≤ x^(4*n^2)*y^(4*n^2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^((n*l+2*a*b)*h))
    exact eq.trans ((Nat.mul_le_mul_right _ loss).trans_eq (mul_comm _ _))
  by_contra! fail
  obtain ⟨l1,l2⟩ := fail
  exact q.not_gt (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge l1) (lt_of_not_ge l2))

end BGT.Gap.Power.Rotations
