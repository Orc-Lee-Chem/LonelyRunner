import SixIntegral

/-! Eliminate p from the integral count by using the same integer pair
floor in both the positive term and the cost of covering the grid. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1500000
variable {N m r p L : ℕ}

theorem pairMin_round (hN : 20 ≤ N) (p : ℕ) :
    2432079*p ≤ 640000*N^2*pairMin N p := by
  have hn : 0 < 640000*N^2 := by positivity
  have ht := Nat.lt_mul_div_succ (2432079*p+640000*N^2-1) hn
  unfold pairMin
  rw [mul_add,mul_one] at ht
  omega

theorem pairMin_scale (hN : 20 ≤ N) (hp : 400*N^2 < p) :
    1521 ≤ pairMin N p := by
  by_contra! hf
  have h : pairMin N p ≤ 1520 := by omega
  linarith only [pairMin_round hN p,hp,Nat.mul_le_mul_left (640000*N^2) h,Nat.zero_le (N^2)]

/-- Sufficient arithmetic test for strictly more than L heavy shifts.
It has no parameter p. The precise factor uses the full defect. -/
def scaledTest (N m r L : ℕ) :=
  L ≤ 1521 ∧
    2432079*(3*m+defect r (m-r)*L)+1920000*N*(2*m-N)*1521 <
      2432079*2*(r*(m-r))*1521

theorem cost_scale (hN : 20 ≤ N) (hm : N ≤ 2*m) (p : ℕ) :
    2432079*(3*m*singleMax N p) ≤
      2432079*(3*p+3*m)+1920000*N*(2*m-N)*pairMin N p := by
  have h₁ : N*singleMax N p ≤ 2*p+N := Nat.mul_div_le _ _
  have h₂ := Nat.mul_le_mul_left (3*(2*m-N)) (pairMin_round hN p)
  have h₃ := congrArg (fun t => t*p) (Nat.sub_add_cancel hm)
  apply le_of_mul_le_mul_left _ (by omega : 0<N)
  linarith only [Nat.mul_le_mul_left (2432079*3*m) h₁,h₂,h₃]

theorem gain_of_scale (hN : 20 ≤ N) (hp : 400*N^2 < p) (hm : N ≤ 2*m)
    (hr : 3 ≤ r) (hr' : 2*r ≤ m) (ht : scaledTest N m r L) :
    gainTest N m r p L := by
  have hF := pairMin_scale hN hp
  obtain ⟨hL,hT⟩ := ht
  have hq : 1920000*N*(2*m-N) ≤ 2432079*2*(r*(m-r)) := by
    linarith only [hT,Nat.zero_le (3*m+defect r (m-r)*L)]
  have h₁ : 1920000*N*(2*m-N)*pairMin N p+2432079*2*(r*(m-r))*1521 ≤
      2432079*2*(r*(m-r))*pairMin N p+1920000*N*(2*m-N)*1521 := by
    nlinarith only [hq,hF]
  have hd : defect r (m-r)+3*m = 2*(r*(m-r))+3 := by
    have hd' := defect_eq_full hr (show 3 ≤ m-r by omega)
    rw [Nat.add_sub_of_le (by omega : r ≤ m)] at hd'
    linarith only [hd']
  refine ⟨hL.trans hF,?_⟩
  linarith only [hT,h₁,cost_scale hN hm p,congrArg (fun t => t*L) hd]

variable {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

theorem vertical_scaled (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (hr : 3 ≤ r) (ha : r ≤ A.card) (hb : r ≤ B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v)
    (ht : scaledTest N (N-1-2*N/5) r L) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    L < H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  have hpp := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have hm' := (unit_cut_totals hN hp hm hU hd s).1
  exact vertical_test hN hp hm hU hd hr ha hb hz h hf
    (gain_of_scale hN hpp (by omega) hr (by omega) ht)

end GB18.Multi
