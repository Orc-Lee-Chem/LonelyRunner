import GroupWindow

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

/-- Local comparison only uses two predecessors at a time, also when
there are many parents. The cost of earlier overlaps is charged once. -/
theorem group_gain {p L M c K : ℕ} {A : Finset ℕ} (r gain : ℕ → ℕ)
    (hr : ∀ a ∈ A, (p:ℤ) ∣ (a:ℤ) - r a*c)
    (pay : ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ a ∈ A, ∀ d < M, gain a +
      (∑ b ∈ A.filter (fun b => b < a), pay a b d) ≤ (marks p L M (r a) d).card)
    (hg : ∀ a ∈ A, ∀ b ∈ A, b < a → ∀ d < M, ∀ e < M,
      (marks p L M (r a) d ∩ marks p L M (r b) e).card ≤ pay a b d)
    (hK : K ≤ ∑ a ∈ A, gain a) : Test p L M c K A := by
  refine ⟨r,hr,?_⟩
  intro d hd
  let F (a : ℕ) := marks p L M (r a) (d a)
  let E (a : ℕ) := A.filter (fun b => b < a)
  let D (a : ℕ) := F a \ ((E a).biUnion F)
  have hcount : ∀ a ∈ A, gain a ≤ (D a).card := by
    intro a ha
    have hsub : F a ∩ ((E a).biUnion F) ⊆ (E a).biUnion (fun b => F a ∩ F b) := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
      obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hi₂
      exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hi₁,hi⟩⟩
    have hle : (F a ∩ ((E a).biUnion F)).card ≤ ∑ b ∈ E a, pay a b (d a) := by
      apply (card_le_card hsub).trans
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      exact hg a ha b h₁ h₂ _ (hd a ha) _ (hd b h₁)
    have hhi : gain a + (∑ b ∈ E a, pay a b (d a)) ≤ (F a).card := hf a ha _ (hd a ha)
    have he := card_sdiff_add_card_inter (F a) ((E a).biUnion F)
    unfold D
    omega
  have noDup : ∀ a ∈ A, ∀ b ∈ A, a < b → Disjoint (D a) (D b) := by
    intro a ha b _ hab
    refine disjoint_left.mpr ?_
    intro i hia hib
    exact (mem_sdiff.mp hib).2 (mem_biUnion.mpr
      ⟨a,mem_filter.mpr ⟨ha,hab⟩,(mem_sdiff.mp hia).1⟩)
  have hdj : (A : Set ℕ).PairwiseDisjoint D := by
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with h|h
    · exact noDup _ ha _ hb h
    · exact (noDup _ hb _ ha h).symm
  have hs : A.biUnion D ⊆ A.biUnion F := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨a,ha,(mem_sdiff.mp hi).1⟩
  apply (hK.trans (sum_le_sum hcount)).trans
  rw [← card_biUnion hdj]
  exact card_le_card hs

#check group_gain
#print axioms group_gain

end GB18.Group
