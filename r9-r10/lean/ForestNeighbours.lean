import ForestPins
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


theorem pinSet.neighbours (h : pinSet p M v U A) (hm : M ≤ p)
    (hu : ∀ y ∈ U, (v y).Coprime p) (ha : 0<A.card) :
    ∃ S : ι → Finset ι, (∀ y ∈ A, S y=A.erase y) ∧
      ∀ y ∈ U, S y ⊆ A ∧ (S y).card=A.card-1 ∧ cone p M v y (S y) := by
  have he (y : ι) : ∃ T : Finset ι, (y ∈ A → T=A.erase y) ∧
      (y ∈ U → T ⊆ A ∧ T.card=A.card-1 ∧ cone p M v y T) := by
    by_cases hy : y ∈ U
    · by_cases hy' : y ∈ A
      · exact ⟨A.erase y,fun _ => rfl,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hy',
           h.cone_of_erase hm (hu y hy) hy (notMem_erase _ _) (Or.inl (h.2 _ hy'))⟩⟩
      by_cases hh : ∃ i ∈ A, ∃ f ∈ sparseLabels p M 3 v U, zeroOn (A.erase i) f ∧ f y ≠ 0
      · obtain ⟨i,hi,hh⟩ := hh
        exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hi,
           h.cone_of_erase hm (hu y hy) hy (fun he => hy' (erase_subset _ _ he)) (Or.inl hh)⟩⟩
      push Not at hh
      obtain ⟨i,hi⟩ := card_pos.mp ha
      exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
        ⟨erase_subset _ _,card_erase_of_mem hi,
         h.cone_of_erase hm (hu y hy) hy (fun he => hy' (erase_subset _ _ he)) (Or.inr hh)⟩⟩
    · exact ⟨A.erase y,fun _ => rfl,fun h => (hy h).elim⟩
  exact ⟨fun y => (he y).choose,fun y => (he y).choose_spec.1,fun y => (he y).choose_spec.2⟩

theorem cone.edge {y i : ι} (hM : 0<M) (h : cone p M v y S)
    (hs : 2 ≤ S.card) (hi : i ∈ S) : free2 p M (v i) (v y) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  intro a c ha hc he
  obtain ⟨h₁,_,h₂⟩ := h i hi j hj a 0 c ha (by rw [abs_zero];omega) hc (by simpa using he)
  exact ⟨h₁,h₂⟩

end GB18.Forest
