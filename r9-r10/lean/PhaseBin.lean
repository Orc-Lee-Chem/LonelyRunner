import PrimeBlockTools

open Finset
open scoped Classical
noncomputable section
namespace GB18.Phase

theorem large_bin (A : Finset ℕ) (x : ℕ → ℝ) :
    ∃ B ⊆ A, A.card ≤ 20 * B.card ∧
    ∀ m ∈ B, ∀ n ∈ B, |Int.fract (x m) - Int.fract (x n)| ≤ 1/20 := by
  let f (m : ℕ) := ⌊20 * Int.fract (x m)⌋₊
  have hf (m : ℕ) : f m ∈ range 20 := by
    rw [mem_range]
    apply (Nat.floor_lt (by exact mul_nonneg (by norm_num) (Int.fract_nonneg _))).2
    norm_num
    linarith [Int.fract_lt_one (x m)]
  let bucket (i : ℕ) := A.filter (fun m => f m = i)
  have total : ∑ i ∈ range 20, (bucket i).card = A.card := by
    simp only [bucket, card_filter]
    rw [sum_comm]
    simp [hf]
  obtain ⟨i, _, hi⟩ := exists_max_image (range 20) (fun i => (bucket i).card)
    ⟨0, mem_range.mpr (by decide)⟩
  refine ⟨bucket i, filter_subset _ _, ?_, ?_⟩
  · calc
      A.card = ∑ j ∈ range 20, (bucket j).card := total.symm
      _ ≤ ∑ _j ∈ range 20, (bucket i).card := sum_le_sum hi
      _ = _ := by simp
  have edge (m : ℕ) (hm : m ∈ bucket i) :
      (i : ℝ) ≤ 20 * Int.fract (x m) ∧ 20 * Int.fract (x m) < (i:ℝ) + 1 := by
    rw [← (mem_filter.mp hm).2]
    exact ⟨Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  intro m hm n hn
  rw [abs_le]
  constructor <;> linarith [edge m hm, edge n hn]

theorem signed_differences (B : Finset ℕ) (hB : 0 < B.card) :
    ∃ C : Finset ℤ, C.card + 1 = 2 * B.card ∧
      ∀ t ∈ C, ∃ m ∈ B, ∃ n ∈ B, t = (m : ℤ) - n := by
  let n := B.min' (card_pos.mp hB)
  have hn : n ∈ B := min'_mem _ _
  have hl (m : ℕ) (hm : m ∈ B) : n ≤ m := min'_le _ _ hm
  let f (m : ℕ) := (m : ℤ) - n
  let g (m : ℕ) := (n : ℤ) - m
  have hd : Disjoint (B.image f) ((B.erase n).image g) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨k,hk,he⟩ := mem_image.mp ht'
    obtain ⟨hk1,hk2⟩ := mem_erase.mp hk
    dsimp [f,g] at he
    have := hl m hm
    have := hl k hk2
    omega
  refine ⟨B.image f ∪ (B.erase n).image g, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, card_image_of_injective _ (show Function.Injective f from by
      intro a b h; simp [f] at h; exact h), card_image_of_injective _ (show Function.Injective g from by
      intro a b h; simp [g] at h; exact h), card_erase_of_mem hn]
    omega
  intro t ht
  rcases mem_union.mp ht with h | h
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact ⟨m,hm,n,hn,rfl⟩
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact ⟨n,hn,m,(mem_erase.mp hm).2,rfl⟩

#check large_bin
#print axioms large_bin
#check signed_differences
#print axioms signed_differences
end GB18.Phase
