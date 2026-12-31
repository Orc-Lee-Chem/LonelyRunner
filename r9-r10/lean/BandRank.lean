import BandField
import BandBudget
import PinRank
namespace GB18.ForestBands
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Mesh GB18.ForestField GB18.Forest GB18.Multi GB18.Label
section
variable [DecidableEq I] {U A : Finset I} {v : I → ℕ} {r : J → ZMod p} {e : I → J}
variable {H : ℕ}
theorem all_mixed (hp : p.Prime) (hM : M ≤ H) (hu : ∀ y ∈ U, ¬p ∣ v y)
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hs : 3 ≤ A.card)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (mixedSpace H M r) e (A.erase i)) :
    ∃ S : I → Finset I, (∀ y ∈ A, S y=A.erase y) ∧
      ∀ y ∈ U, S y ⊆ A ∧ (S y).card=A.card-1 ∧ pairCone p H v y (S y) ∧ cone p M v y (S y) := by
  have hP := mixed_prime hp hu hr hA hs hpin
  have he (y : I) : ∃ T : Finset I, (y ∈ A → T=A.erase y) ∧
      (y ∈ U → T ⊆ A ∧ T.card=A.card-1 ∧ pairCone p H v y T ∧ cone p M v y T) := by
    by_cases hy : y ∈ U
    · have he := fun {t : I} => mixed_eligible (t:=t) hP hM (hp.coprime_iff_not_dvd.mpr (hu y hy)).symm hin hr hA hy
      by_cases hy' : y ∈ A
      · exact ⟨A.erase y,fun _ => rfl,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hy',he (notMem_erase _ _) hpin (Or.inl (hpin y hy'))⟩⟩
      by_cases hh : ∃ i ∈ A, axis p (e y) ∉ expand (mixedSpace H M r) e (A.erase i)
      · obtain ⟨i,hi,hh⟩ := hh
        exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hi,
           he (fun h => hy' (erase_subset _ _ h)) hpin (Or.inl hh)⟩⟩
      push Not at hh
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
      exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
        ⟨erase_subset _ _,card_erase_of_mem hi,
         he (fun h => hy' (erase_subset _ _ h)) hpin (Or.inr hh)⟩⟩
    · exact ⟨A.erase y,fun _ => rfl,fun h => (hy h).elim⟩
  exact ⟨fun y => (he y).choose,fun y => (he y).choose_spec.1,fun y => (he y).choose_spec.2⟩

end
section
variable {N k q Q : ℕ} {v : Fin (N-1) → ℕ}
variable {e : Fin (N-1) → J} {r : J → ZMod p}

theorem modular_budget (hN : 20 ≤ N) (hq : 0<q) (hQ : q ≤ Q) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hin : Set.InjOn e ↑(units p v))
    (hr : ∀ i ∈ units p v, r (e i)=(v i:ZMod p))
    (hj : Fintype.card J=N-1-2*N/5)
    (hk : 3 ≤ k) (hc : budget N Q q (N-1-2*N/5) k)
    (hd : finrank (ZMod p) (mixedSpace (Q*N) (q*N) r) + k ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hs : (units p v).image e=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_image_of_injOn hin,units_card hN hm,hj]
  have he : ∀ j, ∃ i ∈ units p v, e i=j :=
    fun j => mem_image.mp (show j ∈ (units p v).image e from hs.symm ▸ mem_univ _)
  rw [← hj] at hd
  obtain ⟨A,ha,hk',hpin⟩ := coordinate_pins he hd
  obtain ⟨R,hR,hS⟩ := all_mixed hp (Nat.mul_le_mul_right _ hQ) (fun _ h => (mem_filter.mp h).2) hin hr ha (by omega) hpin
  have hU : A ∪ (units p v \ A) = units p v := union_sdiff_of_subset ha
  apply local_core (R:=R) hN hp hv hm hU disjoint_sdiff_self_right (by omega : 0<Q) hq (by omega)
    (fun y hy => (hS y (mem_sdiff.mp hy).1).1) hR
  · rw [hU]
    exact fun y hy => (hS y hy).2
  · rwa [hk']


theorem sorted_budget (hN : 20 ≤ N) (hq : 0<q) (hQ : q ≤ Q) (hp : p.Prime)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hk : 3 ≤ k) (hc : budget N Q q (N-1-2*N/5) k)
    (hd : finrank (ZMod p) (mixedSpace (Q*N) (q*N) (sorted hN h hm)) + k ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨e,hin,hr⟩ := numbering hN h hm
  exact modular_budget hN hq hQ hp hv hm hin hr (Fintype.card_fin _) hk hc hd

end
end
end GB18.ForestBands
