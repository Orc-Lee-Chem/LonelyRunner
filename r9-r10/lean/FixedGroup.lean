import GroupEscape

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

theorem tiled_cost {p L c M t : ℕ} {A : Finset ℕ} (hM : 0 < M) (ht : t ≤ M)
    (h : Cost p L c A M (M-t)) :
    Cost p L c A L (min (L-L/M*t) ((L/M+1)*(M-t))) := by
  have h₁ := repeat_cost h (L/M)
  have h₂ := repeat_cost h (L/M+1)
  by_cases he : L-L/M*t ≤ (L/M+1)*(M-t)
  · rw [min_eq_left he]
    have hh := join_cost h₁ (raw_cost (L-L/M*M))
    rw [Nat.add_sub_of_le (Nat.div_mul_le_self _ _)] at hh
    apply adjust_cost hh le_rfl _ (Finset.Subset.refl _)
    rw [Nat.mul_sub_left_distrib]
    have ht' := Nat.mul_le_mul_left (L/M) ht
    have hle := Nat.div_mul_le_self L M
    omega
  · rw [min_eq_right (le_of_not_ge he)]
    apply adjust_cost h₂ _ le_rfl (Finset.Subset.refl _)
    rw [Nat.succ_mul]
    have hh := Nat.mod_add_div L M
    have hm := Nat.mod_lt L hM
    rw [Nat.mul_comm M] at hh
    omega

theorem fixed_group {p L k : ℕ} {A : Finset ℕ} {v : Fin 19 → ℕ}
    (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hL : 2*p < 20*L) (hle : L ≤ p) (ha : A ⊆ remaining p v)
    (ht : ∀ c ∈ remaining p v, c ∉ A → Cost p L c A L k)
    (hcost : A.card*L+(11-A.card)*k < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  let B := remaining p v
  let order (c : ℕ) := if c ∈ A then (0:ℕ) else 1
  let K (c : ℕ) := if c ∈ A then L else k
  have ht' : Plan p L B order K := by
    intro c h
    by_cases hc : c ∈ A
    · rw [show K c = L by simp [K,hc]]
      exact raw_cost L
    rw [show K c = k by simp [K,hc]]
    apply adjust_cost (ht c h hc) le_rfl le_rfl
    intro a haa
    exact mem_filter.mpr ⟨ha haa,by simp [order,haa,hc]⟩
  have hsum : ∑ c ∈ B, K c < p := by
    have hs : ∑ c ∈ A, K c = A.card*L := by
      calc
        _ = ∑ _ ∈ A, L := sum_congr rfl (fun i hi => by simp [K,hi])
        _ = _ := by simp
    have hs' : ∑ c ∈ B \ A, K c = (B \ A).card*k := by
      calc
        _ = ∑ _ ∈ B \ A, k := sum_congr rfl (fun i hi => by simp [K,(mem_sdiff.mp hi).2])
        _ = _ := by simp
    have hcard : B.card ≤ 11 := remaining_bound 20 p v hm
    rw [← sum_sdiff ha,hs,hs',card_sdiff_of_subset ha,add_comm]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right k
      (Nat.sub_le_sub_right hcard A.card)) _) hcost
  simpa using group_unit 20 p L v order K (by decide) hp hv hm hL hle ht' hsum

#check tiled_cost
#print axioms tiled_cost
#check fixed_group
#print axioms fixed_group

end GB18.Group
