import EchoApply

/- A dimension-two obstruction for an arbitrary numerical budget.
   Includes the original speed branch N=25 with active columns. -/
noncomputable section
namespace GB18.Axial
open Finset Module GB18.ForestField GB18.ForestFlat GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2500000
variable {N p : ℕ} [Fact p.Prime]
variable {w : Fin (N-1) → ℕ}

theorem axial_reduction (hN : 20 ≤ N)
    (hcut : ∀ a b : ℕ, a+b=N-1-2*N/5 → 2 ≤ a → 2 ≤ b → admissible N (a+b) (a*b))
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
  have hone : B.card=1 := by
    have hB := card_pos.mpr hpos
    by_contra hh
    exact hl (quad_core hN hp hp' hv hm hAB (by omega) hB
      (hcut _ _ hab hA (by omega)) hAway)
  obtain ⟨k,hk⟩ := card_eq_one.mp hone
  have hk' : k ∈ B := by rw [hk]; exact mem_singleton_self _
  refine ⟨k,(mem_sdiff.mp hk').1,?_⟩
  have hBA : U \ B=A := Finset.sdiff_sdiff_eq_self hsub
  rw [hk,sdiff_singleton_eq_erase] at hBA
  change sparseAway p _ _ _ w (U.erase k) _
  rw [hBA]
  exact hAway _ hk'

theorem residual_twentyfive {v : Fin (25-1) → ℕ}
    (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card=10)
    (hd : finrank (ZMod p) (shortSpace 500 (sorted (N:=25) (by decide) h hm)) ≤ 12)
    (hl : ¬ lonely 25 v) :
    ∃ i ∈ units (N:=25) p v, isolated 25 p v i := by
  have hcut : ∀ a b : ℕ, a+b=25-1-2*25/5 → 2 ≤ a → 2 ≤ b →
      admissible 25 (a+b) (a*b) := by
    intro a b he ha hb
    have he' : 24 ≤ a*b := by norm_num at he; nlinarith
    rw [he]
    norm_num [admissible,crest]
    <;> omega
  by_cases ht : parallel (shortSpace 500 (sorted (N:=25) (by decide) h hm))
  · exact axial_reduction (N:=25) (by decide) hcut hp hv h hm
      (Nat.add_le_add_right hd 2) ht hl
  exact (hl (sorted_escape (N:=25) (by decide) hp h hv hm
    (near_threshold (by decide)) ht)).elim

theorem active_twentyfive {v : Fin (25-1) → ℕ}
    (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card=10)
    (hd : finrank (ZMod p) (shortSpace 500 (sorted (N:=25) (by decide) h hm)) ≤ 12)
    (ha : active (shortSpace 500 (sorted (N:=25) (by decide) h hm))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(25:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely 25 v
  by_contra hl
  obtain ⟨i,hi,hx⟩ := residual_twentyfive hp h hv hm hd hl
  exact no_isolated (N:=25) (by decide) h hm ha i hi hx

end GB18.Axial
