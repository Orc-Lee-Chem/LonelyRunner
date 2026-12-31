import R9Fixed

/- Transfer a fixed window of length 21 from the exact 21-grid.
   No table size in this construction depends on the prime. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def nearSlot (p r a : ℕ) : Prop :=
  200*|21*(r : ℤ) - (p : ℤ)*a| ≤ p

theorem marked_slot (p L r a d i : ℕ) (hL : p < 10*L)
    (h : nearSlot p r a) (hd : d < 21) (hi : i < 21)
    (hm : marked 21 2 a d i = true) (hmin : 21 ≤ p) :
    marked p L r d i = true := by
  let X := (r : ℤ)*(p+(i : ℤ)-d)
  let Y := (a : ℤ)*(21+(i : ℤ)-d)
  let e := 21*(r : ℤ)-(p : ℤ)*a
  have hx : X = ((r*(p+i-d) : ℕ) : ℤ) := by
    unfold X
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add]
  have hy : Y = ((a*(21+i-d) : ℕ) : ℤ) := by
    unfold Y
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
  have hY : 0 < Y%21 ∧ Y%21 ≤ 2 := by
    rw [hy]
    unfold marked at hm
    exact_mod_cast of_decide_eq_true hm
  have h₁ : 10*|e*((i : ℤ)-d)| ≤ p := by
    rw [abs_mul]
    have hh : |(i : ℤ)-d| ≤ 20 := by rw [abs_le]; omega
    change 200*|e| ≤ p at h
    linarith only [h,mul_le_mul_of_nonneg_left hh (abs_nonneg e)]
  let z := (p : ℤ)*(Y%21) + e*((i : ℤ)-d)
  have hz : 0 < z ∧ z < 21*(p : ℤ) ∧ z ≤ 21*(L : ℤ) := by
    have h₂ : (p : ℤ) ≤ (p : ℤ)*(Y%21) :=
      le_mul_of_one_le_right (by omega) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left hY.2 (Int.natCast_nonneg p)
    unfold z
    have hh := le_abs_self (e*((i : ℤ)-d))
    have hg := neg_le_abs (e*((i : ℤ)-d))
    omega
  have hdiv : (21*(p : ℤ)) ∣ 21*(X % p)-z := by
    refine ⟨(r : ℤ)-a-X/p+Y/21,?_⟩
    have he : 21*X - (p : ℤ)*Y = 21*(p : ℤ)*((r : ℤ)-a)+e*((i : ℤ)-d) := by
      unfold X Y e
      ring
    unfold z
    linear_combination 21*Int.emod_add_mul_ediv X (p : ℤ) -
      (p : ℤ)*Int.emod_add_mul_ediv Y 21 + he
  have h₄ := Int.emod_nonneg X (show (p : ℤ) ≠ 0 by omega)
  have h₅ := Int.emod_lt_of_pos X (show (0 : ℤ) < p by omega)
  have heq := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; omega)
  have ht : 0 < X % p ∧ X % p ≤ L := by omega
  rw [hx] at ht
  unfold marked
  apply decide_eq_true
  exact_mod_cast ht

theorem slot_test (p L r s a b : ℕ) (hmin : 21 ≤ p) (hL : p < 10*L)
    (hr : nearSlot p r a) (hs : nearSlot p s b)
    (h : wedgeTest 21 2 21 a b 3 = true) :
    wedgeTest p L 21 r s 3 = true := by
  unfold wedgeTest
  rw [List.all_eq_true]
  intro d hd
  rw [List.all_eq_true]
  intro e he
  have hd' := List.mem_range.mp hd
  have he' := List.mem_range.mp he
  apply decide_eq_true
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter _),List.toFinset_filter]
  have hh : (List.range 21).toFinset = Finset.range 21 := by ext; simp
  rw [hh]
  apply (wedge_count 21 2 21 a b 3 h d e hd' he').trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi₁,Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp hi₂ with h₁|h₂
  · exact Or.inl (marked_slot p L r a d i hL hr hd' (Finset.mem_range.mp hi₁) h₁ hmin)
  · exact Or.inr (marked_slot p L s b e i hL hs he' (Finset.mem_range.mp hi₁) h₂ hmin)

#print axioms marked_slot
#print axioms slot_test
end R9Corank
