import PinFan
import ForestLinear

/-! Arbitrary numbering of the unit coordinates, including repeated
velocities. In the sorted version the original velocities are distinct. -/
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Multi GB18.Forest
variable {N k : ℕ} {v : Fin (N-1) → ℕ}
variable {e : Fin (N-1) → J} {r : J → ZMod p}

theorem modular_budget (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hin : Set.InjOn e ↑(units p v))
    (hr : ∀ i ∈ units p v, r (e i)=(v i:ZMod p))
    (hj : Fintype.card J=N-1-2*N/5)
    (hk : 3 ≤ k) (hc : budget N (N-1-2*N/5) k)
    (hd : finrank (ZMod p) (shortSpace (20*N) r) + k ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hs : (units p v).image e=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_image_of_injOn hin,units_card hN hm,hj]
  have he : ∀ j, ∃ i ∈ units p v, e i=j :=
    fun j => mem_image.mp (show j ∈ (units p v).image e from hs.symm ▸ mem_univ _)
  rw [← hj] at hd
  obtain ⟨A,ha,hk',hpin⟩ := coordinate_pins he hd
  obtain ⟨R,hR,hS⟩ := all_cones hp (fun _ h => (mem_filter.mp h).2) hin hr ha (by omega) hpin
  have hU : A ∪ (units p v \ A) = units p v := union_sdiff_of_subset ha
  apply local_core (R:=R) hN hp hv hm hU disjoint_sdiff_self_right (by omega)
    (fun y hy => (hS y (mem_sdiff.mp hy).1).1) hR
  · rw [hU]
    exact fun y hy => (hS y hy).2
  · rwa [hk']

theorem card_units_image (hN : 20 ≤ N) (h : Function.Injective v)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5) :
    ((units p v).image v).card = N-1-2*N/5 := by
  rw [card_image_of_injective _ h]
  exact units_card hN hm

def sorted (hN : 20 ≤ N) (h : Function.Injective v) (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5) :
    Fin (N-1-2*N/5) → ZMod p := fun j => (((units p v).image v).orderEmbOfFin (card_units_image hN h hm) j : ZMod p)

theorem numbering (hN : 20 ≤ N) (h : Function.Injective v)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5) :
    ∃ e : Fin (N-1) → Fin (N-1-2*N/5), Set.InjOn e ↑(units p v) ∧
      ∀ i ∈ units p v, sorted hN h hm (e i) = (v i : ZMod p) := by
  let S := (units p v).image v
  let w := S.orderEmbOfFin (card_units_image hN h hm)
  have he (i : Fin (N-1)) : ∃ j : Fin (N-1-2*N/5), i ∈ units p v → w j = v i := by
    by_cases hi : i ∈ units p v
    · have hw : v i ∈ Set.range w := by
        rw [show Set.range w = S from range_orderEmbOfFin S _]
        exact mem_image_of_mem v hi
      obtain ⟨j,hj⟩ := hw
      exact ⟨j,fun _ => hj⟩
    · exact ⟨⟨0,by omega⟩,fun hh => (hi hh).elim⟩
  choose e he using he
  refine ⟨e,?_,?_⟩
  · intro i hi j hj hij
    apply h
    rw [← he i hi,← he j hj,hij]
  · exact fun i hi => congrArg (fun x : ℕ => (x:ZMod p)) (he i hi)

theorem sorted_budget (hN : 20 ≤ N) (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hk : 3 ≤ k) (hc : budget N (N-1-2*N/5) k)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm)) + k ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨e,hin,hr⟩ := numbering hN h hm
  exact modular_budget hN hp hv hm hin hr (Fintype.card_fin _) hk hc hd

theorem sorted_linear (hN : 20 ≤ N) (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : 100*finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm)) + 11*N+75 ≤
      100*(N-1-2*N/5)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) :=
  sorted_budget hN hp h hv hm (k:=(11*N+174)/100) (by omega) (linear_budget hN) (by omega)

end
end GB18.ForestField
