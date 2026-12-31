import GroupWindow

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

/-- Margin allowing the first H residues of an M-grid to survive
the lift to the p-grid. -/
def Margin (p L M H r a : ℕ) : Prop :=
  ((M:ℤ)-1)*|(M:ℤ)*r - (p:ℤ)*a| < p ∧
  (p:ℤ)*H + ((M:ℤ)-1)*|(M:ℤ)*r - (p:ℤ)*a| ≤ (M:ℤ)*L

theorem mark_scale {p L M H r a d i : ℕ} (h : Margin p L M H r a)
    (hd : d < M) (hi : i < M) (hmin : M ≤ p) (hL : L < p)
    (hm : marked M H a d i = true) :
    marked p L r d i = true := by
  let X := (r : ℤ)*(p+(i : ℤ)-d)
  let Y := (a : ℤ)*(M+(i : ℤ)-d)
  let e := (M:ℤ)*r-(p : ℤ)*a
  have hx : X = ((r*(p+i-d) : ℕ) : ℤ) := by
    unfold X
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add]
  have hy : Y = ((a*(M+i-d) : ℕ) : ℤ) := by
    unfold Y
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add]
  have hY : 0 < Y%M ∧ Y%M ≤ H := by
    rw [hy]
    unfold marked at hm
    exact_mod_cast of_decide_eq_true hm
  have h₁ : |e*((i:ℤ)-d)| ≤ ((M:ℤ)-1)*|e| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; omega) (abs_nonneg _)
  let z := (p : ℤ)*(Y%M) + e*((i : ℤ)-d)
  have hM : 0 < (M:ℤ) := by omega
  have hz : 0 < z ∧ z ≤ (M:ℤ)*L := by
    have h₂ : (p : ℤ) ≤ (p : ℤ)*(Y%M) := le_mul_of_one_le_right (by omega) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left hY.2 (Int.natCast_nonneg p)
    change ((M:ℤ)-1)*|e| < p ∧ (p:ℤ)*H + ((M:ℤ)-1)*|e| ≤ (M:ℤ)*L at h
    unfold z
    have hh := le_abs_self (e*((i : ℤ)-d))
    have hg := neg_le_abs (e*((i : ℤ)-d))
    omega
  have hdiv : ((M:ℤ)*p) ∣ (M:ℤ)*(X % p)-z := by
    refine ⟨(r : ℤ)-a-X/p+Y/M,?_⟩
    have he : (M:ℤ)*X - (p : ℤ)*Y = (M:ℤ)*p*((r : ℤ)-a)+e*((i : ℤ)-d) := by
      unfold X Y e
      ring
    unfold z
    linear_combination (M:ℤ)*Int.emod_add_mul_ediv X (p : ℤ) -
      (p : ℤ)*Int.emod_add_mul_ediv Y (M:ℤ) + he
  have h₄ := mul_nonneg hM.le (Int.emod_nonneg X (show (p : ℤ) ≠ 0 by omega))
  have h₅ := mul_lt_mul_of_pos_left (Int.emod_lt_of_pos X (show (0 : ℤ) < p by omega)) hM
  have h₆ := mul_lt_mul_of_pos_left (show (L:ℤ)<p by exact_mod_cast hL) hM
  have heq := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; omega)
  have ht : 0 < X % p ∧ X % p ≤ L := by
    constructor
    · exact pos_of_mul_pos_right (by omega : 0 < (M:ℤ)*(X%p)) hM.le
    · apply (mul_le_mul_iff_right₀ hM).mp
      omega
  rw [hx] at ht
  unfold marked
  apply decide_eq_true
  exact_mod_cast ht

theorem lift_group {p L M H c K : ℕ} {A : Finset ℕ} {r i : ℕ → ℕ}
    (hmin : M ≤ p) (hL : L < p)
    (hr : ∀ a ∈ A, (p:ℤ) ∣ (a:ℤ) - r a*c)
    (h : ∀ a ∈ A, Margin p L M H (r a) (i a))
    (ht : ∀ d : ℕ → ℕ, (∀ a ∈ A, d a < M) →
      K ≤ (A.biUnion fun a => marks M H M (i a) (d a)).card) :
    Test p L M c K A := by
  refine ⟨r,hr,?_⟩
  intro d hd
  apply (ht d hd).trans
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
    ⟨hx,mark_scale (h a ha) (hd a ha) (mem_range.mp hx) hmin hL hh⟩⟩

#check mark_scale
#print axioms mark_scale
#check lift_group
#print axioms lift_group

end GB18.Group
