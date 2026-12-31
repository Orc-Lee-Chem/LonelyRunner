import PairOutside

namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {r : V p} {v : I → ℕ} {e : I → J}

theorem pair_cut (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hd : finrank (ZMod p) (pairSpace r) ≤ 9) :
    ∃ A B, A ∪ B = units (N:=20) p v ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ separated (N:=20) p v A B := by
  let S := units (N:=20) p v
  have hs : S.card = 11 := units_card (N:=20) (by decide) hm
  have hall : S.image e = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hin,hs];simp [J])
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < S.card by omega)
  let P := pairSpace r ⊔ Submodule.span (ZMod p) {axis p (e o)}
  have hP : pairSpace r ≤ P := le_sup_left
  let A := S.filter fun i => axis p (e i) ∈ P
  have ha : o ∈ A := mem_filter.mpr
    ⟨ho,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
  obtain ⟨j,hj⟩ := not_all hd (e o)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (show j ∈ S.image e by rw [hall]; exact mem_univ _)
  have hb : z ∈ S \ A := mem_sdiff.mpr ⟨hz,fun he => hj (mem_filter.mp he).2⟩
  refine ⟨A,S \ A,union_sdiff_of_subset (filter_subset _ _),disjoint_sdiff_self_right,⟨o,ha⟩,⟨z,hb⟩,?_⟩
  intro i hi k hk
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  have hn : axis p (e k) ∉ P := fun h => hk' (mem_filter.mpr ⟨hk,h⟩)
  exact outside_free hp hP hi' hn (mem_filter.mp hi).2 (hr i hi) (hr k hk)

#check pair_cut
#print axioms pair_cut
end
end GB18.Modular
