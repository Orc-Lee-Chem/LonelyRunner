import R9Wedge
import R9Packing

/- Return to the actual time variable. Each strip contains the closed bad arc. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def leftEnd (p a : ℕ) (r s : ℝ) : ℤ := ⌈-((p : ℝ)*r)-(a : ℝ)*s⌉

theorem strip_contains (N p L a : ℕ) (s : ℝ) (hn : 0 < N) (hp : 0 < p)
    (hc : a.Coprime p) (hL : 2*p < N*L) :
    eligibleGrid a p (1 / (N : ℝ)) s ⊆
      strip p L a (leftEnd p a (1 / (N : ℝ)) s) := by
  rw [eligibleGrid_eq_image a p hc hp]
  let x := leftEnd p a (1 / (N : ℝ)) s
  intro j hj
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
  have h₁ : x ≤ m := (Finset.mem_Icc.mp hm).1
  have h₂ := (mem_integerWindow.mp hm).2
  have h₃ : -((p : ℝ)*(1 / N)) - (a : ℝ)*s ≤ x := Int.le_ceil _
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have h₄ : 2*(p : ℝ)*(1/N) < L := by
    have h₅ : 2*(p : ℝ) < (N : ℝ)*L := by exact_mod_cast hL
    field_simp
    linarith only [h₅]
  have h₆ : m - x < (L : ℤ) := by
    exact_mod_cast (show (m : ℝ) - x < (L : ℝ) by linarith only [h₂,h₃,h₄])
  refine Finset.mem_image.mpr ⟨(m-x).toNat,Finset.mem_range.mpr (by omega),?_⟩
  change gridResidue a p (x + ((m-x).toNat : ℤ)) = gridResidue a p m
  congr 1
  omega

theorem wedge_at {ι : Type} [Fintype ι] (N p L : ℕ) (v : ι → ℕ)
    (order K : ℕ → ℕ) (s : ℝ) (hn : 0 < N) (hp : p.Prime)
    (hL : 2*p < N*L) (hle : L ≤ p) (hs : safePhase N p v s)
    (ht : DiscountPlan p L (remaining p v) order K)
    (hcost : ∑ c ∈ remaining p v, (L-K c) < p) :
    ∃ j < p, ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*(((j : ℝ)+s)/p)) := by
  have hc : ∀ c ∈ remaining p v, c.Coprime p := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2).symm
  let x (c : ℕ) := leftEnd p c (1 / (N : ℝ)) s
  obtain ⟨j,hj,hout⟩ := wedge_escape p L _ x order K hp.pos hle hc ht hcost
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

theorem wedge_unit (N p L : ℕ) (v : Fin (N-1) → ℕ)
    (order K : ℕ → ℕ) (hn : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 2*N/5)
    (hL : 2*p < N*L) (hle : L ≤ p)
    (ht : DiscountPlan p L (remaining p v) order K)
    (hcost : ∑ c ∈ remaining p v, (L-K c) < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hn v hv hm
  obtain ⟨j,_,hj⟩ := wedge_at N p L v order K s (by omega) hp hL hle hs ht hcost
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨_,div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hs.1) hp',hj⟩

#print axioms strip_contains
#print axioms wedge_at
#print axioms wedge_unit
end R9Corank
