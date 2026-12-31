import BandRank
import BandThreshold

/-! The mixed space is contained in the usual three-support space.
This gives a direct result under the original single-height rank test. -/
namespace GB18.ForestBands
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.ForestField GB18.Multi
variable {H N : ℕ} {r : J → ZMod p}

theorem pair_le (hH : 2 ≤ H) : pairSpace H r ≤ shortSpace H r := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,j,a,b,ha,hb,he,rfl⟩
  by_cases hij : i=j
  · subst j
    rw [← add_smul]
    rw [← add_mul] at he
    rcases mul_eq_zero.mp he with h|h
    · simp [h]
    have hunit : axis p i ∈ shortSpace H r := by
      apply Submodule.subset_span
      refine ⟨Pi.single i 1,?_,?_,?_,?_⟩
      · have hsub : (univ.filter fun j => (Pi.single i 1 : J → ℤ) j ≠ 0) ⊆ {i} := by
          intro j hj
          have hh := (mem_filter.mp hj).2
          by_contra hn
          simp at hn
          simp [hn] at hh
        exact (card_le_card hsub).trans (by simp)
      · intro j
        by_cases hj : j=i <;> simp [hj] <;> omega
      · rw [sum_eq_single i]
        · simp [h]
        · intro j _ hj; simp [hj]
        · simp
      · intro j; by_cases hj : j=i <;> simp [axis,hj]
    exact Submodule.smul_mem _ _ hunit
  let c := fun t : J => if t=i then a else if t=j then b else 0
  apply Submodule.subset_span
  refine ⟨c,?_,?_,?_,?_⟩
  · have hsub : (univ.filter fun t => c t ≠ 0) ⊆ {i,j} := by
      intro t ht
      have hh := (mem_filter.mp ht).2
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      simp [c,hn.1,hn.2] at hh
    exact (card_le_card hsub).trans (by simp [hij])
  · intro t
    rw [← Int.natCast_natAbs] at ha hb
    unfold c
    split
    · omega
    split <;> omega
  · rw [← sum_subset (subset_univ ({i,j}:Finset J))]
    · simpa [c,hij,Ne.symm hij] using he
    intro t _ hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [c,hn.1,hn.2]
  · intro t
    by_cases hi : t=i
    · simp [axis,c,hi,hij]
    by_cases hj : t=j <;> simp [axis,c,hi,hj,Ne.symm hij]

theorem mixed_le (hH : 2 ≤ H) (hM : M ≤ H) : mixedSpace H M r ≤ shortSpace H r := by
  apply sup_le (pair_le hH)
  apply Submodule.span_le.mpr
  rintro x ⟨a,ha,hb,hc,hd⟩
  exact Submodule.subset_span ⟨a,ha,fun j => (hb j).trans_le hM,hc,hd⟩

variable {v : Fin (N-1) → ℕ}

theorem top_corank_mixed (hN : 20 ≤ N) (hne : N ≠ 22) (hp : p.Prime)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : finrank (ZMod p) (mixedSpace (20*N) (tripleScale N*N) (sorted hN h hm))+
      (N/8+1) ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) :=
  sorted_budget hN (by unfold tripleScale; split <;> omega : 0<tripleScale N)
    (by unfold tripleScale; split <;> omega : tripleScale N≤20) hp h hv hm
    (by omega) (first_corank hN hne) hd

theorem top_corank (hN : 20 ≤ N) (hne : N ≠ 22) (hp : p.Prime)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+
      (N/8+1) ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hq : tripleScale N ≤ 20 := by unfold tripleScale; split <;> omega
  have hs := mixed_le (r:=sorted hN h hm) (by omega : 2 ≤ 20*N) (Nat.mul_le_mul_right N hq)
  exact top_corank_mixed hN hne hp h hv hm
    ((Nat.add_le_add_right (Submodule.finrank_mono hs) _).trans hd)

end
end GB18.ForestBands
