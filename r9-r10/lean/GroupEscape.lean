import GroupWindow

/- Adapted from the minimum-label argument and positive clock construction
in R9Wedge and R9WedgeUnit. K now records cost, not avoided points. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

def Plan (p L : ℕ) (B : Finset ℕ) (order K : ℕ → ℕ) : Prop :=
  ∀ c ∈ B, Cost p L c (B.filter fun a => order a < order c) L (K c)

theorem group_escape (p L : ℕ) (B : Finset ℕ) (x : ℕ → ℤ) (order K : ℕ → ℕ)
    (ht : Plan p L B order K) (hcost : ∑ c ∈ B, K c < p) :
    ∃ j < p, ∀ c ∈ B, j ∉ strip p L c (x c) := by
  let S (c : ℕ) := strip p L c (x c)
  let D (c : ℕ) := (B.filter fun a => order a < order c).biUnion S
  let F (c : ℕ) := S c \ D c
  have hf : ∀ c ∈ B, (F c).card ≤ K c := fun c h => ht c h (x c) x
  have hu : (B.biUnion F).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_biUnion_le.trans_lt ((Finset.sum_le_sum hf).trans_lt hcost)
  obtain ⟨j,hj,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro c h he
  let T := B.filter fun a => j ∈ S a
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image T order ⟨c,Finset.mem_filter.mpr ⟨h,he⟩⟩
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
  apply hout
  refine Finset.mem_biUnion.mpr ⟨b,hb₁,Finset.mem_sdiff.mpr ⟨hb₂,?_⟩⟩
  intro hd
  obtain ⟨a,ha,ha'⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_filter.mp ha
  exact ha₂.not_ge (hmin a (Finset.mem_filter.mpr ⟨ha₁,ha'⟩))

theorem group_at {ι : Type} [Fintype ι] (N p L : ℕ) (v : ι → ℕ)
    (order K : ℕ → ℕ) (s : ℝ) (hn : 0 < N) (hp : p.Prime)
    (hL : 2*p < N*L) (hle : L ≤ p) (hs : safePhase N p v s)
    (ht : Plan p L (remaining p v) order K)
    (hcost : ∑ c ∈ remaining p v, K c < p) :
    ∃ j < p, ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*(((j : ℝ)+s)/p)) := by
  have hc : ∀ c ∈ remaining p v, c.Coprime p := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2).symm
  let x (c : ℕ) := leftEnd p c (1 / (N : ℝ)) s
  obtain ⟨j,hj,hout⟩ := group_escape p L _ x order K ht hcost
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨j,hj,?_⟩
  intro i
  have hg : ∀ n : ℤ, 1 / (N : ℝ) < |(v i : ℝ)*(((j : ℝ)+s)/p)-n| := by
    intro n
    by_cases h : p ∣ v i
    · let u := v i / p
      have hu : u ∈ divided p v := Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
      have hh := hs.2 _ hu (n - (u : ℤ)*j)
      rw [show v i = p*u from (Nat.mul_div_cancel' h).symm]
      push_cast at hh ⊢
      convert hh using 2
      field_simp
      ring
    · have h₀ : v i ∈ remaining p v := Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
      by_contra! hbad
      exact hout _ h₀ (strip_contains N p L _ s hn hp.pos (hc _ h₀) hL
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,n,hbad⟩))
  exact strict_rho hg

theorem group_unit (N p L : ℕ) (v : Fin (N-1) → ℕ)
    (order K : ℕ → ℕ) (hn : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 2*N/5)
    (hL : 2*p < N*L) (hle : L ≤ p)
    (ht : Plan p L (remaining p v) order K)
    (hcost : ∑ c ∈ remaining p v, K c < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hn v hv hm
  obtain ⟨j,_,hj⟩ := group_at N p L v order K s (by omega) hp hL hle hs ht hcost
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨_,div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hs.1) hp',hj⟩


#check group_escape
#print axioms group_escape
#check group_at
#print axioms group_at
#check group_unit
#print axioms group_unit

end GB18.Group
