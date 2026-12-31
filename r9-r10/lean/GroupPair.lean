import GroupScale

/- The two-mark argument of R9Steps now permits a variable denominator. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

theorem mark_step (M a x d k : ℕ) (hM : 3 ≤ M) (h : a*x%M = 1) (hd : d < M)
    (hk : 0 < k) (hk' : k ≤ 2) :
    marked M 2 a d ((d+x*k)%M) = true := by
  have hrem : (M+(d+x*k)%M-d)%M = (x*k)%M := by
    rw [show M+(d+x*k)%M-d = (M-d)+(d+x*k)%M by omega,
      Nat.add_mod_mod,show M-d+(d+x*k) = M+x*k by omega,Nat.add_mod_left]
  have he : (a*(M+(d+x*k)%M-d))%M = k := by
    rw [Nat.mul_mod,hrem,
      ← Nat.mul_mod,← Nat.mul_assoc,Nat.mul_mod,h,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  unfold marked
  simp [he,hk,hk']

theorem three_steps (M a b x y : ℕ)
    (hM : 3 ≤ M) (hx : 0 < x) (hx' : x < M) (hy : 0 < y) (hy' : y < M)
    (hxy : x ≠ y) (hadd : x+y ≠ M) (ha : a*x%M = 1) (hb : b*y%M = 1) :
    wedgeTest M 2 M a b 3 = true := by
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
  have hh : (List.range M).toFinset = Finset.range M := by ext; simp
  rw [hh]
  let S := (Finset.range M).filter fun i => marked M 2 a d i || marked M 2 b e i
  let P (k : ℕ) := (d+x*k)%M
  let Q (k : ℕ) := (e+y*k)%M
  have hm (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) : P k ∈ S ∧ Q k ∈ S := by
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        Bool.or_eq_true_iff.mpr (Or.inl (mark_step M a x d k hM ha hd' hk hk'))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        Bool.or_eq_true_iff.mpr (Or.inr (mark_step M b y e k hM hb he' hk hk'))⟩⟩
  obtain ⟨hp₁,hq₁⟩ := hm 1 (by decide) (by decide)
  obtain ⟨hp₂,hq₂⟩ := hm 2 (by decide) (by decide)
  have move (z u : ℕ) (hu : u < M) :
      (z+u*2)%M = (z+u*1)%M + u ∨ (z+u*2)%M + M = (z+u*1)%M + u := by
    have ht := Nat.mod_lt (z+u*1) (show 0 < M by omega)
    rw [show (z+u*2)%M = ((z+u*1)%M+u)%M by rw [Nat.mod_add_mod]; congr 1; omega]
    by_cases h : (z+u*1)%M+u < M
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have hmP : P 2 = P 1+x ∨ P 2+M=P 1+x := move d x hx'
  have hmQ : Q 2 = Q 1+y ∨ Q 2+M=Q 1+y := move e y hy'
  have hp : P 1 ≠ P 2 := by omega
  have hq : Q 1 ≠ Q 2 := by omega
  have hout : ∃ i ∈ S, i ≠ P 1 ∧ i ≠ P 2 := by
    by_contra! hn
    have h₁ : Q 1 = P 1 ∨ Q 1 = P 2 := or_iff_not_imp_left.mpr (hn _ hq₁)
    have h₂ : Q 2 = P 1 ∨ Q 2 = P 2 := or_iff_not_imp_left.mpr (hn _ hq₂)
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact hq (h₁.trans h₂.symm)
    · omega
    · omega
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


theorem pair_scaled {p L M H r s i j t : ℕ}
    (hp : M ≤ p) (hL : L < p)
    (hr : Margin p L M H r i) (hs : Margin p L M H s j)
    (ht : wedgeTest M H M i j t = true) :
    wedgeTest p L M r s t = true := by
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
  have hh : (List.range M).toFinset = Finset.range M := by ext; simp
  rw [hh]
  apply (wedge_count M H M i j t ht d e hd' he').trans
  apply card_le_card
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk₁,Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp hk₂ with h₁|h₂
  · exact Or.inl (mark_scale hr hd' (mem_range.mp hk₁) hp hL h₁)
  · exact Or.inr (mark_scale hs he' (mem_range.mp hk₁) hp hL h₂)

#check mark_step
#print axioms mark_step
#check three_steps
#print axioms three_steps
#check pair_scaled
#print axioms pair_scaled

end GB18.Group
