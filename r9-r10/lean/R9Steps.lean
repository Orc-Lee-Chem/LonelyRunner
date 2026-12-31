import R9Slot

/- Two steps, in a circle of odd size 21, that are not equal up to sign.
   Each gives a pair in its marked set. The two pairs cannot coincide. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem step_mark (a x d k : ℕ) (h : a*x%21 = 1) (hd : d < 21)
    (hk : 0 < k) (hk' : k ≤ 2) :
    marked 21 2 a d ((d+x*k)%21) = true := by
  have he : (a*(21+(d+x*k)%21-d))%21 = k := by
    rw [Nat.mul_mod,show (21+(d+x*k)%21-d)%21 = (x*k)%21 by omega,
      ← Nat.mul_mod,← Nat.mul_assoc,Nat.mul_mod,h,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  unfold marked
  simp [he,hk,hk']

theorem three_marks (a b x y : ℕ)
    (hx : 0 < x) (hx' : x < 21) (hy : 0 < y) (hy' : y < 21)
    (hxy : x ≠ y) (hadd : x+y ≠ 21) (ha : a*x%21 = 1) (hb : b*y%21 = 1) :
    wedgeTest 21 2 21 a b 3 = true := by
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
  let S := (Finset.range 21).filter fun i => marked 21 2 a d i || marked 21 2 b e i
  let P (k : ℕ) := (d+x*k)%21
  let Q (k : ℕ) := (e+y*k)%21
  have hm (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) : P k ∈ S ∧ Q k ∈ S := by
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
        Bool.or_eq_true_iff.mpr (Or.inl (step_mark a x d k ha hd' hk hk'))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
        Bool.or_eq_true_iff.mpr (Or.inr (step_mark b y e k hb he' hk hk'))⟩⟩
  obtain ⟨hp₁,hq₁⟩ := hm 1 (by decide) (by decide)
  obtain ⟨hp₂,hq₂⟩ := hm 2 (by decide) (by decide)
  have hp : P 1 ≠ P 2 := by unfold P; omega
  have hq : Q 1 ≠ Q 2 := by unfold Q; omega
  have hout : ∃ i ∈ S, i ≠ P 1 ∧ i ≠ P 2 := by
    by_contra! hn
    have h₁ : Q 1 = P 1 ∨ Q 1 = P 2 := or_iff_not_imp_left.mpr (hn _ hq₁)
    have h₂ : Q 2 = P 1 ∨ Q 2 = P 2 := or_iff_not_imp_left.mpr (hn _ hq₂)
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact hq (h₁.trans h₂.symm)
    · unfold P Q at h₁ h₂
      omega
    · unfold P Q at h₁ h₂
      omega
    · exact hq (h₁.trans h₂.symm)
  obtain ⟨i,hi,h₁,h₂⟩ := hout
  have hsub : ({i,P 1,P 2} : Finset ℕ) ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact hi
    · exact hp₁
    · exact hp₂
  apply le_trans _ (Finset.card_le_card hsub)
  simp [h₁,h₂,hp]

#print axioms step_mark
#print axioms three_marks
end R9Corank
