import HeavyGain
import SixGrid
import EndpointFloor

namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1000000

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

theorem vertical_gain (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : N ≤ 5*A.card) (hb : N ≤ 5*B.card)
    (hz : safePhase N p v s)
    (h : ∀ i ∈ A, ∀ k ∈ B, free2 p (20*N) (v i) (v k)) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    (32079*N+3600000*(3*N-5*(A.card+B.card)))*p <
        640000*N^3*H.card + 18000*p ∧ H ⊆ six p (hits A E) (hits B E) := by
  obtain ⟨hm',ht⟩ := unit_cut_totals hN hp hm hU hd s
  have hc := shift_cover hp.pos hz hU hf
  refine many_heavy_gain hN hp' hm' ha hb (fun j _ => hits_le A _ j)
    (fun j _ => hits_le B _ j) hc ht ?_
  rw [cross_hits A B _ (grid_sub N p v s), mul_sum]
  calc
    _ = ∑ _i ∈ A, ∑ _k ∈ B, 2432079*p := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum (fun k hk => improved_floor hN hp.pos s (v i) (v k) (h i hi k hk))

end GB18.Multi
