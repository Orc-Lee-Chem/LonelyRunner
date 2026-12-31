import SlopePhase

/-! Summation of the entering-end charges, in natural-number arithmetic. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1300000
variable {p Q L H a b E : ℕ} {e d : ℤ} {S : Finset ℕ}

theorem slope_progression_cost (p Q a b L H : ℕ) :
    2*(∑ i ∈ range L, (p+a*b*Q*(3*(i+1)+1+H))) =
      2*p*L+a*b*Q*L*(3*L+5+2*H) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem slope_linear_cost (hp : 160000 ≤ p) (ha : 0<a) (hab : a≤b) (hb : b≤9)
    (hc : a.Coprime b) (hl : 100*b*L ≤ p) (hh : H=p/4000+1) :
    10000*(a*(3*L+5+2*H)) ≤ 312*p := by
  by_cases heq : a=b
  · subst a
    have h₁ : b=1 := by simpa [Nat.Coprime] using hc
    subst b
    omega
  · have h₁ : 9*a ≤ 8*b := by omega
    have h₂ : a ≤ 8 := by omega
    have h₃ := Nat.mul_le_mul_right L h₁
    have h₄ := Nat.mul_le_mul_right (5+2*H) h₂
    linarith only [h₃,h₄,hp,hl,show 4000*H ≤ p+4000 by omega]

theorem slope_total_cost (hp : 160000 ≤ p) (hQ : 1000000 ≤ Q)
    (hS : 234*Q ≤ 1000*S.card) (hb : 0<b) (hl : 100*b*L ≤ p)
    (hc : 10000*(a*(3*L+5+2*H)) ≤ 312*p)
    (ht : 2*p*E ≤ 2*p*L+a*b*Q*L*(3*L+5+2*H)) :
    1000000*(S.card+E) ≤ 675*p*S.card := by
  have hp₁ : 0<p := by omega
  have h₁ := Nat.mul_le_mul hc hl
  have h₂ := Nat.mul_le_mul_right Q h₁
  have h₃ : 1000000*E ≤ 1000000*L+156*p*Q := by
    apply le_of_mul_le_mul_left _ hp₁
    linarith only [ht,h₂]
  have hn : 234000 ≤ S.card := by omega
  have h₄ : 100*L ≤ p := by linarith only [hl,Nat.mul_le_mul_right L (show 1≤b by omega)]
  linarith only [h₃,h₄,Nat.mul_le_mul_left p hS,Nat.mul_le_mul_left p hn,
    Nat.mul_le_mul_right S.card hp]

theorem slope_entry_cost (hp : 160000 ≤ p) (ha : 0<a) (hab : a≤b) (hb : b≤9)
    (hc : a.Coprime b) (hQ : Q.Prime) (hQ' : 1000000 ≤ Q) (he : |e|=1)
    (hd : |d| < Q) (hS : S ⊆ range Q) (hS' : 234*Q ≤ 1000*S.card) :
    1000000*(S.card + ∑ α ∈ S, ((range (p/(100*b))).filter
      (fun i => slopeEntry p a b e d ((α:ℝ)/Q) (i+1))).card) ≤ 675*p*S.card := by
  let L := p/(100*b)
  let H := p/4000+1
  let P := fun (α i : ℕ) => slopeEntry p a b e d ((α:ℝ)/Q) (i+1)
  have hl : 100*b*L ≤ p := Nat.mul_div_le _ _
  apply slope_total_cost hp hQ' hS' (by omega : 0<b) hl
    (slope_linear_cost hp ha hab hb hc hl (show H=p/4000+1 from rfl))
  have h (i) (hi : i ∈ range L) :
      p*(S.filter (fun α : ℕ => P α i)).card ≤ p+a*b*Q*(3*(i+1)+1+H) := by
    exact slope_phase_count hp ha hab hb
      ((Nat.mul_le_mul_left _ (show i+1 ≤ L from mem_range.mp hi)).trans hl)
      hQ he hd hS
  have hbound := Nat.mul_le_mul_left 2 (sum_le_sum h)
  rw [← mul_sum,← mul_assoc,slope_progression_cost] at hbound
  change 2*p*(∑ α ∈ S, ((range L).filter (P α)).card) ≤ _
  rw [show (∑ α ∈ S, ((range L).filter (P α)).card) =
      ∑ i ∈ range L, (S.filter (fun α : ℕ => P α i)).card by
    simp only [card_filter]
    rw [sum_comm]]
  exact hbound

#check slope_progression_cost
#print axioms slope_progression_cost
#check slope_linear_cost
#print axioms slope_linear_cost
#check slope_total_cost
#print axioms slope_total_cost
#check slope_entry_cost
#print axioms slope_entry_cost

end GB18.Multi
