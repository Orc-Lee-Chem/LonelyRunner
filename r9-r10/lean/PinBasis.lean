import PinRows

/-! A minimal complement made from coordinate axes, in the actual
residue field. No comparison of ranks across different fields is needed. -/
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

variable [DecidableEq I] {U A : Finset I} {k : ℕ}
variable {W : Submodule (ZMod p) (J → ZMod p)} {e : I → J}

def expand (W : Submodule (ZMod p) (J → ZMod p)) (e : I → J) (A : Finset I) :=
  W ⊔ Submodule.span (ZMod p) (↑(A.image fun i => axis p (e i)) : Set (J → ZMod p))

theorem axis_mem {i : I} (hi : i ∈ A) : axis p (e i) ∈ expand W e A :=
  Submodule.mem_sup_right (Submodule.subset_span (mem_image_of_mem _ hi))

theorem expand_le {P : Submodule (ZMod p) (J → ZMod p)} (h : W ≤ P)
    (h' : ∀ i ∈ A, axis p (e i) ∈ P) : expand W e A ≤ P := by
  apply sup_le h
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact h' i hi

theorem expand_card (h : expand W e A = ⊤) :
    Fintype.card J ≤ finrank (ZMod p) W + A.card := by
  let T := A.image fun i => axis p (e i)
  let V := Submodule.span (ZMod p) (↑T : Set (J → ZMod p))
  have hv : finrank (ZMod p) V ≤ T.card := by
    simpa using (finrank_span_le_card (R:=ZMod p) (↑T : Set (J → ZMod p)))
  have hh := Submodule.finrank_sup_add_finrank_inf_eq W V
  change W ⊔ V = ⊤ at h
  rw [h,finrank_top,finrank_pi] at hh
  have hc : T.card ≤ A.card := card_image_le
  omega

theorem coordinate_pins (he : ∀ j, ∃ i ∈ U, e i=j)
    (hd : finrank (ZMod p) W + k ≤ Fintype.card J) :
    ∃ A ⊆ U, A.card=k ∧ ∀ i ∈ A, axis p (e i) ∉ expand W e (A.erase i) := by
  let H := U.powerset.filter (fun T => expand W e T = ⊤)
  have hu : U ∈ H := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (Subset.refl _),top_unique ?_⟩
    intro x _
    have hx : (∑ j : J, x j • axis p j) = x := by
      funext u
      simp [axis,Finset.sum_apply,Pi.single_apply]
    rw [← hx]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    obtain ⟨i,hi,rfl⟩ := he j
    exact axis_mem hi
  obtain ⟨T,ht,hmin⟩ := exists_min_image H Finset.card ⟨U,hu⟩
  obtain ⟨ht',htop⟩ := mem_filter.mp ht
  have htu := mem_powerset.mp ht'
  have hk : k ≤ T.card := by have := expand_card htop; omega
  obtain ⟨A,ha,hk⟩ := exists_subset_card_eq hk
  refine ⟨A,ha.trans htu,hk,?_⟩
  intro i hi he'
  have hi' : axis p (e i) ∈ expand W e (T.erase i) :=
    expand_le (W:=W) (e:=e) (A:=A.erase i) (P:=expand W e (T.erase i))
      le_sup_left (fun j hj => axis_mem (mem_erase.mpr
        ⟨(mem_erase.mp hj).1,ha (mem_erase.mp hj).2⟩)) he'
  have hm : T.erase i ∈ H := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans htu),?_⟩
    apply top_unique
    rw [← htop]
    apply expand_le le_sup_left
    intro j hj
    by_cases hji : j=i
    · rwa [hji]
    exact axis_mem (mem_erase.mpr ⟨hji,hj⟩)
  exact (card_erase_lt_of_mem (ha hi)).not_ge (hmin _ hm)

end
end GB18.ForestField
