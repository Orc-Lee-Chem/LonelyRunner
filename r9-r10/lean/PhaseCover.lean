import PhasePair

open Finset PrimeBlockTools
open scoped Classical
noncomputable section
namespace GB18.Phase

theorem upper_bad {a Q : ℕ} (hQ : 0 < Q) (ha : a.Coprime Q) :
    10 * (bad a Q).card ≤ Q + 10 := by
  have h := (eligibleGrid_card_bounds a Q ha hQ (r:=1/20) (by norm_num) (by norm_num) 0).2
  unfold bad
  exact_mod_cast (show 10 * ((eligibleGrid a Q (1/20) 0).card:ℝ) ≤ Q + 10 by linarith)

theorem upper_block {D : Finset ℕ} {Q : ℕ} (hQ : 0 < Q)
    (hn : D.Nonempty) (hc : D.card ≤ 8) (hd : ∀ a ∈ D, a.Coprime Q) :
    200 * (D.biUnion (fun a => bad a Q)).card ≤ 153 * Q + 3000 := by
  obtain ⟨a,ha⟩ := hn
  let F (b : ℕ) := bad b Q \ bad a Q
  have hw (b : ℕ) (hb : b ∈ D.erase a) : 200 * (F b).card ≤ 19*Q+400 := by
    have hl := two_bad (b:=b) hQ (hd a ha)
    rw [inter_comm] at hl
    have hu := upper_bad hQ (hd b (mem_erase.mp hb).2)
    have he := card_sdiff_add_card_inter (bad b Q) (bad a Q)
    dsimp [F]
    omega
  have hpart : 200 * ((D.erase a).biUnion F).card ≤ 7*(19*Q+400) := by
    calc
      _ ≤ 200 * ∑ b ∈ D.erase a, (F b).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ b ∈ D.erase a, 200 * (F b).card := mul_sum _ _ _
      _ ≤ ∑ _b ∈ D.erase a, (19*Q+400) := sum_le_sum hw
      _ = (D.erase a).card * (19*Q+400) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem ha]; omega)
  have hsub : D.biUnion (fun b => bad b Q) ⊆ bad a Q ∪ (D.erase a).biUnion F := by
    intro t ht
    obtain ⟨b,hb,htb⟩ := mem_biUnion.mp ht
    by_cases hta : t ∈ bad a Q
    · exact mem_union_left _ hta
    have hba : b ≠ a := by rintro rfl; contradiction
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hba,hb⟩,mem_sdiff.mpr ⟨htb,hta⟩⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have := upper_bad hQ (hd a ha)
  omega

#check upper_bad
#print axioms upper_bad
#check upper_block
#print axioms upper_block
end GB18.Phase
