import LiftRange

/- For N=22 two pins can be joined to a separated flat by adjoining
   the axis of a zero column. -/
noncomputable section
namespace GB18.Axial
open Finset Module GB18.ForestField GB18.ForestFlat GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 3000000
variable {p : ℕ} [Fact p.Prime]
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {W : Submodule (ZMod p) (J → ZMod p)} {g : I → J} {U : Finset I} {o l : I}

theorem independent_pin (hc : 3 ≤ Fintype.card J)
    (ht : parallel W) {z : J} (hz : ∀ x ∈ W, x z = 0) :
    ∃ j k : J, j ≠ k ∧ k ≠ z ∧ ∃ a : ZMod p, axis p j - a • axis p k ∈ W := by
  obtain ⟨j,k,hjk,a,ha⟩ := ht
  by_cases h : k = z
  · subst k
    have he := hz _ ha
    have hzero : a = 0 := by simpa [axis, Pi.single_eq_of_ne hjk.symm] using he
    subst a
    have ht' : ¬ (univ : Finset J) ⊆ {j,z} := by
      intro hx
      have hw := card_le_card hx
      rw [card_univ, show ({j,z} : Finset J).card=2 by simp [hjk]] at hw
      omega
    change ¬ ∀ u ∈ (univ : Finset J), u ∈ ({j,z}:Finset J) at ht'
    push Not at ht'
    obtain ⟨u,_,hu⟩ := ht'
    simp only [mem_insert,mem_singleton,not_or] at hu
    exact ⟨j,u,Ne.symm hu.1,hu.2,0,by simpa using ha⟩
  exact ⟨j,k,hjk,h,a,ha⟩

theorem add_zero_trace (ho : o ∈ U) (hne : g l ≠ g o)
    (hin : Set.InjOn g ↑U) (hz : ∀ x ∈ W, x (g o)=0) :
    o ∉ trace U g (expand W g {l}) ∧
    trace U g (expand W g {l,o}) = insert o (trace U g (expand W g {l})) := by
  let P := expand W g {l}
  let Q := expand W g {l,o}
  have hz' (x) (hx : x ∈ P) : x (g o)=0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [image_singleton,coe_singleton] at hv
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [hz _ hu,axis,Pi.single_eq_of_ne hne.symm]
  have hP : P ≤ Q := by
    apply expand_le le_sup_left
    intro i hi
    exact axis_mem (mem_insert.mpr (Or.inl (mem_singleton.mp hi)))
  have hQ : Q ≤ P ⊔ Submodule.span (ZMod p) {axis p (g o)} := by
    apply expand_le (le_trans (show W ≤ P from le_sup_left) le_sup_left)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Submodule.mem_sup_left (axis_mem (mem_singleton_self _))
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  constructor
  · intro h
    have hx := hz' _ (mem_filter.mp h).2
    simp [axis] at hx
  ext i
  rw [mem_insert]
  constructor
  · intro hi
    by_cases he : i=o
    · exact Or.inl he
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have hneq : g o ≠ g i := fun h => he (hin hi ho h.symm)
    obtain ⟨u,hu,v,hv,heq⟩ := Submodule.mem_sup.mp (hQ hx)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hz₀ := congrFun heq (g o)
    have hb : b=0 := by simpa [axis,hz' _ hu,Pi.single_eq_of_ne hneq] using hz₀
    subst b
    rw [zero_smul,add_zero] at heq
    exact Or.inr (mem_filter.mpr ⟨hi,heq ▸ hu⟩)
  · rintro (rfl|hi)
    · exact mem_filter.mpr ⟨ho,axis_mem (by simp)⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hP (mem_filter.mp hi).2⟩

theorem pair_twenty_two {v : Fin (22-1) → ℕ}
    (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card=8)
    (hd : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm)) ≤ 10)
    (ht : parallel (shortSpace 440 (sorted (N:=22) (by decide) h hm)))
    (hf : ¬ lonely 22 v) :
    ∃ i ∈ units (N:=22) p v, ∃ j ∈ units (N:=22) p v, i≠j ∧
        isolated 22 p v i ∧ isolated 22 p v j := by
  let U := units (N:=22) p v
  let W := shortSpace 440 (sorted (N:=22) (by decide) h hm)
  change finrank (ZMod p) W ≤ 10 at hd
  have hd' : finrank (ZMod p) W+2 ≤ 13 := by omega
  have hp' := sorted_prime (N:=22) (by decide) hp h hm hd'
  obtain ⟨o,ho,hi₀⟩ := even_isolated hp hp' hv h hm hd hf
  obtain ⟨g,hin,hr⟩ := numbering (N:=22) (by decide) h hm
  have hu : U.card=13 := units_card (N:=22) (by decide) hm
  have him : U.image g=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hin,card_univ,hu,Fintype.card_fin]
  have honto : ∀ j, ∃ i ∈ U, g i=j :=
    fun j => mem_image.mp (show j ∈ U.image g from him.symm ▸ mem_univ _)
  have hz := column_zero (N:=22) ho hi₀ hin hr him
  obtain ⟨j,k,hjk,hko,a,hp₀⟩ := independent_pin
    (by rw [Fintype.card_fin]; decide) ht hz
  obtain ⟨i,hi,rfl⟩ := honto j
  obtain ⟨l,hl,rfl⟩ := honto k
  have hil : i≠l := fun h => hjk (congrArg g h)
  let P := expand W g {l}
  let A := trace U g P
  let B := U \ A
  have hlA : axis p (g l) ∈ P := axis_mem (mem_singleton_self _)
  have hiA : axis p (g i) ∈ P := by
    have hw : axis p (g i) - a • axis p (g l) ∈ P := Submodule.mem_sup_left hp₀
    simpa only [sub_add_cancel] using P.add_mem hw (P.smul_mem a hlA)
  have hx : ({i,l} : Finset (Fin (22-1))) ⊆ A :=
    insert_subset (mem_filter.mpr ⟨hi,hiA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hl,hlA⟩))
  have hA := card_le_card hx
  rw [show ({i,l} : Finset (Fin (22-1))).card=2 by simp [hil]] at hA
  have hsub : A ⊆ U := filter_subset _ _
  have hAB : A ∪ B=U := union_sdiff_of_subset hsub
  have hD : Disjoint A B := disjoint_sdiff_self_right

  let Q := expand W g {l,o}
  let C := trace U g Q
  let F := U \ C
  obtain ⟨hn,hc⟩ := add_zero_trace ho hko hin hz
  have hca : C.card=A.card+1 := by
    change C=insert o A at hc
    rw [hc,card_insert_of_notMem hn]
  have hsub' : C ⊆ U := filter_subset _ _
  have hCF : C ∪ F=U := union_sdiff_of_subset hsub'
  have hab : A.card+B.card=13 := by rwa [← hAB,card_union_of_disjoint hD] at hu
  have hcf : C.card+F.card=13 := by
    rwa [← hCF,card_union_of_disjoint (show Disjoint C F from disjoint_sdiff_self_right)] at hu
  have hpos : F.Nonempty := trace_proper honto (by
    rw [Fintype.card_fin]
    have hx : ({l,o} : Finset (Fin (22-1))).card ≤ 2 := by
      by_cases hlo : l=o <;> simp [hlo]
    omega)
  have hAway : ∀ y ∈ B, sparseAway p (20*22) (20*22) 2 v A (v y) :=
    trace_away (by decide) hp' hin hr le_sup_left
  have hAway' : ∀ y ∈ F, sparseAway p (20*22) (20*22) 2 v C (v y) :=
    trace_away (by decide) hp' hin hr le_sup_left
  have hF : F.card=1 := by
    have hpos' := card_pos.mpr hpos
    by_contra hne
    apply hf
    by_cases h3 : 3 ≤ A.card
    · exact quad_core (N:=22) (by decide) hp hp' hv hm hAB (by omega)
        (by omega) (nearby_admissible (N:=22) (by decide) hab (by simp <;> omega) (by simp <;> omega)) hAway
    exact quad_core (N:=22) (by decide) hp hp' hv hm hCF (by omega)
      (by omega) (nearby_admissible (N:=22) (by decide) hcf (by simp <;> omega) (by simp <;> omega)) hAway'
  obtain ⟨j,hj⟩ := card_eq_one.mp hF
  have hj' : j ∈ F := by rw [hj]; exact mem_singleton_self _
  have hoC : o ∈ C := mem_filter.mpr ⟨ho,axis_mem (by simp)⟩
  refine ⟨o,ho,j,(mem_sdiff.mp hj').1,?_,hi₀,?_⟩
  · exact fun he => (mem_sdiff.mp hj').2 (he ▸ hoC)
  have he : U \ F=C := Finset.sdiff_sdiff_eq_self hsub'
  rw [hj,sdiff_singleton_eq_erase] at he
  change sparseAway p _ _ _ v (U.erase j) _
  rw [he]
  exact hAway' _ hj'

end GB18.Axial
