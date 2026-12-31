import SpreadSums
import SixGrid
noncomputable section
namespace GB18.Incidence
open Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


variable {w : Fin (N-1) → ℕ}

theorem sparse_lift (hN : 20≤N) (hp : p.Prime) (hw : ∀ i, 0<w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card=2*N/5)
    (hb : meetsBudget N p w (units p w)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) := by
  change lonely N w
  by_contra hl
  obtain ⟨s,hs⟩ := PrimeBlockTools.safe_phase_for_block N p hN w hw hm
  have hc : (units p w).card = N-1-2*N/5 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ w i)
    rw [hm,card_univ,Fintype.card_fin] at h
    unfold units
    omega
  obtain ⟨j,hj,hg⟩ := sparse_escape hN (U:=units p w) (by omega) (by omega) hp
    (fun i hi => (mem_filter.mp hi).2) hb s
  have hcov := shift_cover hp.pos hs (union_empty (units p w)) hl j (mem_range.mp hj)
  have h₁ : hits (units p w) (grid N p w s) j=0 := by
    unfold hits
    rw [card_eq_zero,filter_eq_empty_iff]
    exact hg
  have h₂ : hits ∅ (grid N p w s) j=0 := by simp [hits]
  omega

theorem sparse_triples (hN : 20≤N) (hp : p.Prime) (hw : ∀ i, 0<w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card=2*N/5)
    (hf : ∀ i ∈ units p w, ∀ k ∈ (units p w).erase i, free2 p (20*N) (w i) (w k))
    (hd : tripleCount N p w (units p w) ≤ 2*((units p w).card:ℝ)^2) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) :=
  sparse_lift hN hp hw hm (no_pairs_budget hf hd)

end GB18.Incidence
