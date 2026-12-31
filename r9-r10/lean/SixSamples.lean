import SixScale

/-! Exact integral counts at the historical test sizes and the next three
sizes after twenty. The constants are checked by kernel reduction. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1100000

def sampleHeavy (N : ℕ) := match N with
  | 20 => 1428
  | 21 => 833
  | 22 => 364
  | 23 => 882
  | 50 => 330
  | 100 => 153
  | _ => 0

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

theorem sample_scale (h : N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 50 ∨ N = 100) :
    scaledTest N (N-1-2*N/5) ((39*N+199)/200) (sampleHeavy N - 1) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold scaledTest <;> decide

theorem vertical_samples (hN : N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 50 ∨ N = 100)
    (hp : p.Prime) (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 39*N ≤ 200*A.card) (hb : 39*N ≤ 200*B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    sampleHeavy N ≤ H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  have ht := sample_scale hN
  obtain ⟨h₁,h₂⟩ := vertical_scaled (by omega) hp hm hU hd
    (r:=(39*N+199)/200) (by omega) (by omega) (by omega) hz h hf ht
  exact ⟨by omega,h₂⟩

end GB18.Multi
