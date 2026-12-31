import R9WedgeUnit

/- Uniform specialization with two fixed anchors. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem fixed_anchors (N p L k a b : ℕ) (v : Fin (N-1) → ℕ)
    (hn : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 2*N/5)
    (hL : 2*p < N*L) (hle : L ≤ p)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b → PairTest p L a b c k)
    (hcost : 2*L + (N-1-2*N/5-2)*(L-k) < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let B := remaining p v
  let E := (B.erase a).erase b
  let rank (c : ℕ) : ℕ := if c ∈ E then 1 else 0
  let K (c : ℕ) := if c ∈ E then k else 0
  have ha' : a ∉ E := by simp [E]
  have hb' : b ∉ E := by simp [E]
  have hb₀ : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hcard : E.card ≤ N-1-2*N/5-2 := by
    have h := remaining_bound N p v hm
    unfold E
    rw [Finset.card_erase_of_mem hb₀,Finset.card_erase_of_mem (show a ∈ B from ha)]
    unfold B
    omega
  apply wedge_unit N p L v rank K hn hp hv hm hL hle
  · intro c hc
    by_cases he : c ∈ E
    · obtain ⟨hcb,hca⟩ := Finset.mem_erase.mp he
      exact Or.inr ⟨a,ha,b,hb,by simp [rank,ha',he],by simp [rank,hb',he],
        by simpa [K,he] using ht c hc (Finset.mem_erase.mp hca).1 hcb⟩
    · exact Or.inl (by simp [K,he])
  · let f (c : ℕ) := L-K c
    have hsum : ∑ c ∈ E, f c = E.card*(L-k) := by
      calc
        _ = ∑ _c ∈ E, (L-k) := Finset.sum_congr rfl (fun c hc => by simp [f,K,hc])
        _ = _ := by rw [Finset.sum_const,smul_eq_mul]
    have h₀ := Finset.add_sum_erase B f ha
    have h₁ := Finset.add_sum_erase (B.erase a) f hb₀
    change ∑ c ∈ B, f c < p
    rw [← h₀,← h₁,hsum]
    have h₂ := Nat.mul_le_mul_right (L-k) hcard
    rw [show f a = L by simp [f,K,ha'],show f b = L by simp [f,K,hb']]
    omega

theorem pair_twenty (p L k a b : ℕ) (v : Fin 19 → ℕ)
    (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 8)
    (hL : 2*p < 20*L) (hle : L ≤ p)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b → PairTest p L a b c k)
    (hcost : 2*L + 9*(L-k) < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  have h := fixed_anchors 20 p L k a b v (by decide) hp hv hm hL hle ha hb hab ht hcost
  norm_num at h
  exact h

#print axioms fixed_anchors
#print axioms pair_twenty
end R9Corank
