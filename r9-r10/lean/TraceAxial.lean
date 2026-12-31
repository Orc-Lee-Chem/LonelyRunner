import TraceColumn
import TracePrime
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


variable {w : Fin (N-1) → ℕ}

def parallel (W : Submodule (ZMod p) (J → ZMod p)) : Prop :=
  ∃ j k : J, j≠k ∧ ∃ a : ZMod p, axis p j - a • axis p k ∈ W

theorem odd_parallel (hN : 20 ≤ N) (hc : N=21 ∨ N=23)
    (hp : p.Prime) (hv : ∀ i, 0 < w i) (h : Function.Injective w)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5)
    (ht : parallel (shortSpace (20*N) (sorted hN h hm)))
    (hl : ¬ lonely N w) : ∃ i ∈ units p w, isolated N p w i := by
  have hp' := sorted_prime hN hp h hm hd
  let U := units p w
  let W := shortSpace (20*N) (sorted hN h hm)
  obtain ⟨g,hin,hr⟩ := numbering hN h hm
  have hu : U.card=N-1-2*N/5 := units_card hN hm
  have him : U.image g=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hin,card_univ,hu,Fintype.card_fin]
  have honto : ∀ j, ∃ i ∈ U, g i=j :=
    fun j => mem_image.mp (show j ∈ U.image g from him.symm ▸ mem_univ _)
  obtain ⟨j,k,hjk,a,hp₀⟩ := ht
  obtain ⟨i,hi,rfl⟩ := honto j
  obtain ⟨l,hl',rfl⟩ := honto k
  have hil : i≠l := fun h => hjk (congrArg g h)
  let P := expand W g {l}
  let A := trace U g P
  let B := U \ A
  have hpos : B.Nonempty := trace_proper honto (by
    rw [Fintype.card_fin,card_singleton]
    change finrank (ZMod p) W+2 ≤ N-1-2*N/5 at hd
    omega)
  have hlA : axis p (g l) ∈ P := axis_mem (mem_singleton_self _)
  have hiA : axis p (g i) ∈ P := by
    have hw : axis p (g i) - a • axis p (g l) ∈ P := Submodule.mem_sup_left hp₀
    simpa only [sub_add_cancel] using P.add_mem hw (P.smul_mem a hlA)
  have hx : ({i,l} : Finset (Fin (N-1))) ⊆ A :=
    insert_subset (mem_filter.mpr ⟨hi,hiA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hl',hlA⟩))
  have hA := card_le_card hx
  rw [show ({i,l} : Finset (Fin (N-1))).card=2 by simp [hil]] at hA
  have hsub : A ⊆ U := filter_subset _ _
  have hAB : A ∪ B=U := union_sdiff_of_subset hsub
  have hD : Disjoint A B := disjoint_sdiff_self_right
  have hab : A.card+B.card=N-1-2*N/5 := by rwa [← hAB,card_union_of_disjoint hD] at hu
  have hAway : ∀ y ∈ B, sparseAway p (20*N) (20*N) 2 w A (w y) :=
    trace_away (by omega) hp' hin hr le_sup_left
  apply odd_isolated hc
  refine ⟨B,sdiff_subset,hpos,?_,?_⟩
  · by_contra! hB
    apply hl
    exact quad_core hN hp hp' hv hm hAB (by omega)
      (card_pos.mpr hpos) (nearby_admissible (by omega) hab (by split <;> omega) hB) hAway
  · change ∀ y ∈ B, sparseAway p _ _ _ w (U \ (U \ A)) (w y)
    rw [Finset.sdiff_sdiff_eq_self hsub]
    exact hAway

theorem sorted_odd_active (hN : 20 ≤ N) (hc : N=21 ∨ N=23)
    (hp : p.Prime) (h : Function.Injective w) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5)
    (ha : active (shortSpace (20*N) (sorted hN h hm)))
    (ht : parallel (shortSpace (20*N) (sorted hN h hm))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) := by
  change lonely N w
  by_contra hl
  obtain ⟨i,hi,hx⟩ := odd_parallel hN hc hp hv h hm hd ht hl
  exact no_isolated hN h hm ha i hi hx

theorem sorted_even_active {u : Fin (22-1) → ℕ}
    (hp : p.Prime) (h : Function.Injective u) (hv : ∀ i, 0 < u i)
    (hm : (univ.filter (fun i => p ∣ u i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm)) ≤ 10)
    (ha : active (shortSpace 440 (sorted (N:=22) (by decide) h hm))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(22:ℝ) ≤ min (Int.fract ((u i:ℝ)*t)) (1-Int.fract ((u i:ℝ)*t)) := by
  change lonely 22 u
  by_contra hl
  have hd' : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm))+2 ≤ 13 :=
    by omega
  have hp' := sorted_prime (N:=22) (by decide) hp h hm hd'
  obtain ⟨i,hi,hx⟩ := even_isolated hp hp' hv h hm hd hl
  exact no_isolated (N:=22) (by decide) h hm ha i hi hx

end
end GB18.ForestFlat
