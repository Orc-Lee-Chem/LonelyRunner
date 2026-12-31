import PinRank

/-! Adjacent sizes and exact polynomial checks. -/
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Forest
variable {N : ℕ} {v : Fin (N-1) → ℕ}

theorem small_budget : budget 21 12 3 ∧ budget 22 13 4 ∧ budget 23 13 3 ∧
    budget 50 29 6 ∧ budget 100 59 11 := by
  unfold budget
  decide

theorem nearby (hN : 20 ≤ N) (hp : p.Prime) (h : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : let d := finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))
          ((N=21 ∨ N=22) ∧ d ≤ 9) ∨ (N=23 ∧ d ≤ 10) ∨
          (N=50 ∧ d ≤ 23) ∨ (N=100 ∧ d ≤ 48)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := small_budget
  rcases hd with ⟨hN'|hN',hd⟩|⟨hN',hd⟩|⟨hN',hd⟩|⟨hN',hd⟩
  · exact sorted_budget hN hp h hv hm (k:=3) (by decide) (by rw [hN'];exact h₁) (by omega)
  · exact sorted_budget hN hp h hv hm (k:=4) (by decide) (by rw [hN'];exact h₂) (by omega)
  · exact sorted_budget hN hp h hv hm (k:=3) (by decide) (by rw [hN'];exact h₃) (by omega)
  · exact sorted_budget hN hp h hv hm (k:=6) (by decide) (by rw [hN'];exact h₄) (by omega)
  · exact sorted_budget hN hp h hv hm (k:=11) (by decide) (by rw [hN'];exact h₅) (by omega)

end
end GB18.ForestField
