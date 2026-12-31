import MixedTriple

/-! The second factorial moment and the third mixed moment on a single block. -/
namespace GB18.Multi
open Finset
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {p : ℕ}

def pairs (A : Finset ι) (E : ι → Finset ℕ) :=
  ∑ i ∈ A, ∑ k ∈ A.erase i, (E i ∩ E k).card

theorem pair_count (A : Finset ι) (E : ι → Finset ℕ) (hs : ∀ i, E i ⊆ range p) :
    (∑ j ∈ range p, hits A E j * (hits A E j-1)) = pairs A E := by
  simp only [ordered_hits,pairs]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [hits,card_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have aux : (range p).filter (fun j => j ∈ E i ∧ j ∈ E k) = E i ∩ E k := by
    ext j
    simp only [mem_filter,mem_inter]
    exact and_iff_right_of_imp (fun h => hs i h.1)
  rw [← aux,card_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ E i <;> simp [h]

theorem eleven_point {x : ℕ} (h : 1 ≤ x) :
    21*(x*(x-1))+110 ≤ x*(x-1)*x+110*x := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 1+y-1=y by omega]
  by_cases h' : y ≤ 9
  · have hh : 19*y ≤ y^2+90 := by nlinarith
    linarith only [Nat.mul_le_mul_right y hh]
  · have hh : 19*y ≤ y^2+90 := by nlinarith
    linarith only [Nat.mul_le_mul_right y hh]

theorem eleven_lower (A : Finset ι) (E : ι → Finset ℕ) (hs : ∀ i, E i ⊆ range p)
    (hh : ∀ j < p, 1 ≤ hits A E j) :
    21*pairs A E+110*p ≤ mixedTriples A A E + 110*(∑ j ∈ range p, hits A E j) := by
  have ht := sum_le_sum (s:=range p) (fun j hj => eleven_point (hh j (mem_range.mp hj)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,← mul_sum,pair_count A E hs] at ht
  rw [← mixed_count A A E hs]
  unfold third
  simpa only [mul_comm p 110] using ht

theorem triple_split {A : Finset ι} (E : ι → Finset ℕ) {i k : ι}
    (hi : i ∈ A) (hk : k ∈ A.erase i) :
    (∑ l ∈ A, (E i ∩ E k ∩ E l).card) =
      (∑ l ∈ (A.erase i).erase k, (E i ∩ E k ∩ E l).card) + 2*(E i ∩ E k).card := by
  rw [← add_sum_erase _ _ hi,← add_sum_erase (A.erase i) _ hk]
  rw [inter_eq_left.mpr (inter_subset_left : E i ∩ E k ⊆ E i),
    inter_eq_left.mpr (inter_subset_right : E i ∩ E k ⊆ E k)]
  ring

end GB18.Multi

