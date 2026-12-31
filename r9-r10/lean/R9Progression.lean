import R9Spacing

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- All restrictions on the integer drifts and on the denominator of a safe
phase have disappeared. Every safe phase works. -/
theorem progression_at {ι : Type} [Fintype ι] (N p k L : ℕ) (s : ℝ)
    (v : ι → ℕ) (M E : Finset ℕ) (z : ℕ → ℤ) (T : ℕ → ℕ)
    (hn : 0 < N) (hp : 0 < p) (hs : safePhase N p v s)
    (hcover : ∀ b ∈ remaining p v, b ∈ M ∨ b ∈ E)
    (hc : ∀ b ∈ M, 0 < b ∧ b.Coprime p ∧ (p : ℤ) ∣ (b : ℤ)*k-z b)
    (hcost : ∑ b ∈ M, envCost N p L (z b) < N*p)
    (he : ∀ b ∈ E, (p : ℤ) ∣ (b : ℤ)*k-z b ∧ separatedSteps N p (T b) (z b))
    (hbudget : (∑ b ∈ E, (L/(T b+1)+1)) ≤ L) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨j,_,hj⟩ := env_escape N p k L s M z hn hp hc hcost
  let G (b : ℕ) := killed N p k j L b s
  have hb : ∀ b ∈ E, (G b).card ≤ L/(T b+1)+1 :=
    fun b hb => spaced_cap N p k j L (T b) b s (z b) hn hp (he b hb).1 (he b hb).2
  have hlt : (E.biUnion G).card < (Finset.range (L+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hb).trans hbudget))
  obtain ⟨i,hi,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have h₀ : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 < orbitPoint p k j s i := by
    apply div_pos _ hp'
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs.1)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨orbitPoint p k j s i,ht,?_⟩
  intro r
  apply strict_rho
  by_cases hd : p ∣ v r
  · intro n
    let a := v r / p
    have ha : a ∈ divided p v := Finset.mem_image.mpr
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
    have hw := hs.2 _ ha (n - (a : ℤ)*(j + (i : ℤ)*k))
    rw [show v r = p*a from (Nat.mul_div_cancel' hd).symm]
    push_cast at hw ⊢
    convert hw using 2
    unfold orbitPoint
    field_simp
    ring
  · have hr : v r ∈ remaining p v := Finset.mem_image.mpr
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
    rcases hcover (v r) hr with hm|he'
    · exact hj _ hm i h₀
    · intro n
      by_contra! h
      exact hout (Finset.mem_biUnion.mpr ⟨v r,he',Finset.mem_filter.mpr ⟨hi,n,h⟩⟩)

/-- Each exceptional speed knocks out at most one position of the progression.
The number of main speeds and the sum of their signed magnitudes enter the cost. -/
theorem progression (N p k L : ℕ) (v : Fin (N-1) → ℕ)
    (E : Finset ℕ) (z : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hc : ∀ b ∈ remaining p v, (p : ℤ) ∣ (b : ℤ)*k-z b)
    (hcost : ∑ b ∈ remaining p v \ E, envCost N p L (z b) < N*p)
    (he : ∀ b ∈ E, separatedSteps N p L (z b)) (hbudget : E.card ≤ L) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  let B := remaining p v
  apply progression_at N p k L s v (B \ E) (E ∩ B) z (fun _ => L)
    (by omega) hp.pos hs
  · intro b hb
    by_cases h : b ∈ E
    · exact Or.inr (Finset.mem_inter.mpr ⟨h,hb⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hb,h⟩)
  · intro b hb
    have h := (Finset.mem_sdiff.mp hb).1
    have hz := hc b h
    obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp h
    rw [← hi'] at hz ⊢
    exact ⟨hv i,(hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2).symm,hz⟩
  · exact hcost
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_inter.mp hb
    exact ⟨hc b hb₂,he b hb₁⟩
  · simp only [Nat.div_eq_of_lt (Nat.lt_succ_self L),zero_add,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Finset.card_le_card Finset.inter_subset_left).trans hbudget

#print axioms progression_at
#print axioms progression
end R9Corank
