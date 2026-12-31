import TraceGlobal
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


variable {w : Fin (N-1) → ℕ} {g : Fin (N-1) → J}

def active (W : Submodule (ZMod p) (J → ZMod p)) : Prop :=
  ∀ j : J, ∃ x ∈ W, x j ≠ 0

theorem column_zero {i : Fin (N-1)}
    (hi : i ∈ units p w) (ha : isolated N p w i)
    (hin : Set.InjOn g ↑(units p w)) (hr : ∀ j ∈ units p w, r (g j)=(w j:ZMod p))
    (him : (units p w).image g=univ) :
    ∀ x ∈ shortSpace (20*N) r, x (g i) = 0 := by
  let K : Submodule (ZMod p) (J → ZMod p) := {
    carrier := {x | x (g i) = 0}
    add_mem' := by
      change ∀ {x y : J → ZMod p}, x (g i)=0 → y (g i)=0 → (x+y) (g i)=0
      intro x y hx hy
      simp [hx,hy]
    zero_mem' := rfl
    smul_mem' := by
      change ∀ (a : ZMod p) {x : J → ZMod p}, x (g i)=0 → (a • x) (g i)=0
      intro a x hx
      simp [hx]
  }
  suffices hK : shortSpace (20*N) r ≤ K from fun x hx => hK hx
  apply Submodule.span_le.mpr
  rintro x ⟨c,hs,hc,he,hx⟩
  let U := units p w
  let A := U.filter (fun j => c (g j) ≠ 0)
  have hs' : A ⊆ U := filter_subset _ _
  have hA : A.card ≤ 3 := by
    have h : A.image g ⊆ (univ.filter fun j => c j ≠ 0) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
    rw [← card_image_of_injOn (show Set.InjOn g ↑A from
      fun _ hj _ hk => hin (hs' hj) (hs' hk))]
    exact (card_le_card h).trans hs
  have he' : (p:ℤ) ∣ ∑ j ∈ A, c (g j)*w j := by
    rw [sum_subset hs' (fun j hj hn => by
      have h : c (g j)=0 := by
        by_contra hh
        exact hn (mem_filter.mpr ⟨hj,hh⟩)
      simp [h])]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [← him,sum_image hin] at he
    exact (sum_congr rfl (fun j hj => by rw [hr j hj])).symm.trans he
  have hbound (j : Fin (N-1)) : |c (g j)| < ((20*N:ℕ):ℤ) := by
    have := hc (g j)
    apply abs_lt.mpr
    omega
  change x (g i)=0
  rw [hx]
  suffices c (g i)=0 by simp [this]
  by_contra hn
  have hi' : i ∈ A := mem_filter.mpr ⟨hi,hn⟩
  rw [← add_sum_erase A _ hi'] at he'
  exact ha (A.erase i) (erase_subset_erase _ hs') (by rw [card_erase_of_mem hi'];omega)
    (c (g i)) hn (hbound i) (fun j => c (g j)) (fun j _ => hbound j) he'

theorem no_isolated (hN : 20 ≤ N) (h : Function.Injective w)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (ha : active (shortSpace (20*N) (sorted hN h hm))) :
    ∀ i ∈ units p w, ¬ isolated N p w i := by
  obtain ⟨g,hin,hr⟩ := numbering hN h hm
  have him : (units p w).image g=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hin,card_univ,units_card hN hm,Fintype.card_fin]
  intro i hi ha'
  obtain ⟨x,hx,hx'⟩ := ha (g i)
  exact hx' (column_zero hi ha' hin hr him x hx)

end
end GB18.ForestFlat
