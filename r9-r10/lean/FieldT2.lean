-- The sorted 11-vector in the 20-runner instance of the public second branch.
import FieldCut
import Mathlib.Data.Finset.Sort

namespace GB18.Modular
open Finset Module GB18.Multi GB18.Mesh PrimeBlockTools
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {v : I → ℕ}

theorem card_units_image (h : Function.Injective v)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    ((units (N:=20) p v).image v).card = 11 := by
  rw [card_image_of_injective _ h]
  exact units_card (N:=20) (by decide) hm

def sorted (h : Function.Injective v) (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    V p := fun j => (((units (N:=20) p v).image v).orderEmbOfFin (card_units_image h hm) j : ZMod p)

theorem numbering (h : Function.Injective v)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    ∃ e : I → J, Set.InjOn e ↑(units (N:=20) p v) ∧
      ∀ i ∈ units (N:=20) p v, sorted h hm (e i) = (v i : ZMod p) := by
  let S := (units (N:=20) p v).image v
  let w := S.orderEmbOfFin (card_units_image h hm)
  have he (i : I) : ∃ j : J, i ∈ units (N:=20) p v → w j = v i := by
    by_cases hi : i ∈ units (N:=20) p v
    · have hw : v i ∈ Set.range w := by
        rw [show Set.range w = S from range_orderEmbOfFin S _]
        exact mem_image_of_mem v hi
      obtain ⟨j,hj⟩ := hw
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  choose e he using he
  refine ⟨e,?_,?_⟩
  · intro i hi j hj hij
    apply h
    rw [← he i hi,← he j hj,hij]
  · exact fun i hi => congrArg (fun x : ℕ => (x:ZMod p)) (he i hi)

theorem sorted_reduction (hp : p.Prime) (hp' : 400 ≤ p)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace (sorted h hm)) ≤ 9)
    (hl : ¬ lonely 20 v) :
    finrank (ZMod p) (shortSpace (sorted h hm)) = 9 ∧ ∃ i, loneColumn p v i := by
  obtain ⟨e,hin,hr⟩ := numbering h hm
  exact mod_reduction hp hp' hv hm hin hr hd hl

theorem sorted_rank_eight (hp : p.Prime) (hp' : 400 ≤ p)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace (sorted h hm)) ≤ 8) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely 20 v
  by_contra hl
  have hh := (sorted_reduction hp hp' h hv hm (by omega) hl).1
  omega

end
end GB18.Modular
