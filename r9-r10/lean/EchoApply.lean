import EchoMain
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}

open GB18.ForestFlat GB18.Mesh GB18.Multi
variable {v : Fin (N-1) → ℕ}

theorem scored_lift (hN : 20≤N) (hp : p.Prime)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card=2*N/5)
    {S : ℝ} (ht : scoreBudget N (N-1-2*N/5) S)
    {e : Fin (N-1) → J} {r : J → ZMod p}
    (hin : Set.InjOn e ↑(units p v)) (hr : ∀ i ∈ units p v, r (e i)=(v i:ZMod p))
    (hn : ¬parallel (shortSpace (20*N) r))
    (hb : projectionCount (units p v) e (shortSpace (20*N) r) ≤ S) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely N v
  by_contra hl
  obtain ⟨s,hs⟩ := PrimeBlockTools.safe_phase_for_block N p hN v hv hm
  have hc := units_card hN hm
  obtain ⟨j,hj,hg⟩ := scored_escape (S:=S) hN hp (U:=units p v)
    (fun i hi => (mem_filter.mp hi).2) (by omega) (by rwa [hc]) hin hr hn hb s
  have hcov := shift_cover hp.pos hs (union_empty (units p v)) hl j (mem_range.mp hj)
  have h₁ : hits (units p v) (grid N p v s) j=0 := by
    unfold hits
    rw [card_eq_zero,filter_eq_empty_iff]
    exact hg
  have h₂ : hits ∅ (grid N p v s) j=0 := by simp [hits]
  omega

theorem sorted_escape (hN : 20≤N) (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card=2*N/5)
    (ht : threshold N (N-1-2*N/5))
    (hn : ¬parallel (shortSpace (20*N) (sorted hN h hm))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨e,hin,hr⟩ := numbering hN h hm
  have hc := units_card hN hm
  apply scored_lift hN hp hv hm ht hin hr hn
  have h' := projection_count_le (by omega) hin hn
  rw [hc] at h'
  exact h'

theorem odd_residual (hN : 20≤N) (hc : N=21 ∨ N=23)
    (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card=2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5)
    (hl : ¬lonely N v) :
    ∃ i ∈ units p v, isolated N p v i := by
  by_cases hn : parallel (shortSpace (20*N) (sorted hN h hm))
  · exact odd_parallel hN hc hp hv h hm hd hn hl
  exact (hl (sorted_escape hN hp h hv hm (near_threshold (by omega)) hn)).elim

theorem sorted_odd (hN : 20≤N) (hc : N=21 ∨ N=23)
    (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card=2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5)
    (ha : active (shortSpace (20*N) (sorted hN h hm))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely N v
  by_contra hl
  obtain ⟨i,hi,hx⟩ := odd_residual hN hc hp h hv hm hd hl
  exact no_isolated hN h hm ha i hi hx

end GB18.Harmonic
