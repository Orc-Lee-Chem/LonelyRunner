import SingletonSurplus

/-! A pair of distinct edges uses at most the excess outside the isolated column. -/
namespace GB18.Multi
open Finset GB18.Mesh PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {p : ℕ} {A : Finset ι} {a b c d z : ι}

theorem double_excess (E : ι → Finset ℕ) (hs : ∀ i, E i ⊆ range p)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hcd : c ≠ d) (hn : ({a,b} : Finset ι) ≠ {c,d})
    (hcover : ∀ j < p, 1 ≤ hits A E j + hits {z} E j) :
    p + (∑ j ∈ range p, hits A E j * hits {z} E j) + ((E a ∩ E b) \ E z).card +
      ((E c ∩ E d) \ E z).card ≤ ∑ j ∈ range p, (hits A E j + hits {z} E j) := by
  let T := fun i k => (E i ∩ E k) \ E z
  have hsmall {i k} (hi : i ∈ A) (hk : k ∈ A) (hik : i ≠ k) {j} (hj : j ∈ T i k) :
      2 ≤ hits A E j ∧ (hits A E j ≤ 2 → ({i,k} : Finset ι) = A.filter (fun r => j ∈ E r)) := by
    obtain ⟨hi',hk'⟩ := mem_inter.mp (mem_sdiff.mp hj).1
    have hsub : ({i,k} : Finset ι) ⊆ A.filter (fun r => j ∈ E r) :=
      insert_subset (mem_filter.mpr ⟨hi,hi'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk,hk'⟩))
    have hsize : ({i,k} : Finset ι).card = 2 := by simp [hik]
    exact ⟨hsize.ge.trans (card_le_card hsub),fun h => eq_of_subset_of_card_le hsub (by rw [hsize]; exact h)⟩
  have ht (j) (hj : j ∈ range p) :
      1+hits A E j*hits {z} E j+(if j ∈ T a b then 1 else 0)+(if j ∈ T c d then 1 else 0)
        ≤ hits A E j + hits {z} E j := by
    by_cases hz : j ∈ E z
    · have hy : hits {z} E j = 1 := by rw [hits,card_filter,sum_singleton,ite_eq_left hz]
      simp [T,hz,hy,add_comm]
    · have hy : hits {z} E j = 0 := by rw [hits,card_filter,sum_singleton,ite_eq_right hz]
      rw [hy,mul_zero,add_zero,add_zero]
      have := hcover j (mem_range.mp hj)
      by_cases hi : j ∈ T a b
      · rw [ite_eq_left hi]
        obtain ⟨h₁,h₂⟩ := hsmall ha hb hab hi
        split
        · rename_i hk
          obtain ⟨_,h₃⟩ := hsmall hc hd hcd hk
          by_contra! hg
          exact hn ((h₂ (by omega)).trans (h₃ (by omega)).symm)
        · omega
      · rw [ite_eq_right hi]
        split
        · rename_i hk
          have := (hsmall hc hd hcd hk).1
          omega
        · omega
  have he (i k) : (range p).filter (fun j => j ∈ T i k) = T i k := by
    ext j
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => hs i (mem_inter.mp (mem_sdiff.mp h).1).1)
  have hh := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,he,he,
      sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  exact hh

end GB18.Multi
