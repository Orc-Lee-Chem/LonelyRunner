import BandCompare

/-! Lower heights for the two odd neighbours of 22. -/
noncomputable section
namespace GB18.ForestBands
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1300000
variable {N p : ℕ} [Fact p.Prime] {v : Fin (N-1) → ℕ}

theorem near_mixed_budget (hn : N=21 ∨ N=23) :
    budget N 11 1 (N-1-2*N/5) 3 ∧ budget N 7 2 (N-1-2*N/5) 3 ∧
    budget N 6 3 (N-1-2*N/5) 3 := by
  rcases hn with rfl|rfl <;> unfold budget numer <;> decide

theorem near_mixed (hN : 20 ≤ N) (hn : N=21 ∨ N=23) (hp : p.Prime)
    (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : let r := sorted hN h hm
          finrank (ZMod p) (mixedSpace (11*N) N r) + 3 ≤ N-1-2*N/5 ∨
          finrank (ZMod p) (mixedSpace (7*N) (2*N) r) + 3 ≤ N-1-2*N/5 ∨
          finrank (ZMod p) (shortSpace (6*N) r) + 3 ≤ N-1-2*N/5) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := near_mixed_budget hn
  rcases hd with hd|hd|hd
  · exact sorted_budget hN (q:=1) (Q:=11) (by decide) (by decide) hp h hv hm
      (by decide : 3≤3) h₁ (by rw [one_mul]; exact hd)
  · exact sorted_budget hN (q:=2) (Q:=7) (by decide) (by decide) hp h hv hm
      (by decide : 3≤3) h₂ hd
  have hs := mixed_le (r:=sorted hN h hm) (by omega : 2 ≤ 6*N) (by omega : 3*N ≤ 6*N)
  exact sorted_budget hN (q:=3) (Q:=6) (by decide) (by decide) hp h hv hm
    (by decide : 3≤3) h₃ ((Nat.add_le_add_right (Submodule.finrank_mono hs) _).trans hd)

end GB18.ForestBands
