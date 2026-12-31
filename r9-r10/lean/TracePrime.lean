import TraceGlobal
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


theorem rank_prime (hM : 0<M) (hp : p.Prime)
    (hin : Set.InjOn e ↑U) (hr : ∀ j ∈ U, r (e j)=(v j:ZMod p))
    (him : U.image e=univ)
    (hd : finrank (ZMod p) (shortSpace M r)+2 ≤ Fintype.card J) :
    M^2 ≤ p := by
  let W := shortSpace M r
  let H := min M p
  have hH : 0<H := lt_min hM hp.pos
  have hp' : H ≤ p := min_le_right _ _
  have hW : shortSpace H r ≤ W := by
    apply Submodule.span_mono
    rintro x ⟨c,hs,hc,he,hx⟩
    exact ⟨c,hs,fun j => (hc j).trans_le (min_le_left _ _),he,hx⟩
  have honto : ∀ j, ∃ i ∈ U, e i=j :=
    fun j => mem_image.mp (show j ∈ U.image e from him.symm ▸ mem_univ _)
  obtain ⟨A,hA,hcard,hpin⟩ := coordinate_pins honto hd
  have hzero (i j : I) (hi : i ∈ A) (hj : j ∈ A) (hji : j ≠ i)
      (a b : ℤ) (ha : |a| < (H:ℤ)) (hb : |b| < (H:ℤ)) (he : (p:ℤ) ∣ a*v i+b*v j) :
      a=0 := by
    let P := expand W e (A.erase i)
    have hw : shortSpace H r ≤ P := hW.trans le_sup_left
    have hi' : i ∈ U \ trace U e P :=
      mem_sdiff.mpr ⟨hA hi,fun h => hpin i hi (mem_filter.mp h).2⟩
    have hj' : j ∈ trace U e P :=
      mem_filter.mpr ⟨hA hj,axis_mem (mem_erase.mpr ⟨hji,hj⟩)⟩
    by_contra hn
    exact trace_away hH hp' hin hr hw i hi' {j} (singleton_subset_iff.mpr hj')
      (by simp) a hn ha (fun _ => b) (fun _ _ => hb) (by simpa using he)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(A.erase i).card by rw [card_erase_of_mem hi];omega)
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  have hf : free2 p H (v i) (v j) := by
    intro a b ha hb he
    exact ⟨hzero i j hi hj hji a b ha hb he,
      hzero j i hj hi hji.symm b a hb ha (by rwa [add_comm])⟩
  have hsq := square_pack hp.pos hf
  have hle : M ≤ p := by
    by_contra! h
    rw [show H=p from min_eq_right h.le] at hsq
    nlinarith [hp.two_le]
  rwa [show H=M from min_eq_left hle] at hsq

variable {w : Fin (N-1) → ℕ}

theorem sorted_prime (hN : 20 ≤ N) (hp : p.Prime) (h : Function.Injective w)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5) :
    20*N ≤ p := by
  obtain ⟨g,hin,hr⟩ := numbering hN h hm
  have him : (units p w).image g=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hin,card_univ,units_card hN hm,Fintype.card_fin]
  have hsq := rank_prime (M:=20*N) (by omega) hp hin hr him (by rwa [Fintype.card_fin])
  nlinarith

end
end GB18.ForestFlat
