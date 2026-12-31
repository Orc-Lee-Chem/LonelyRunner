import TenSampling

/-! A uniform finite-orbit obstruction contradicts many surviving tours
on every translated prime grid. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


theorem reject_shifts {P : ℝ → Prop} (h : Frequent P)
    {L : ℕ} (hL : 0<L) (f : ℕ → ℝ) (hf : ∀ j, 0≤f j)
    (ht : ∀ x : ℝ, 9*((range L).filter (fun j : ℕ => P (x+f j))).card ≤ 2*L) : False := by
  obtain ⟨Q,hQ,_,_,hu⟩ := h 0
  let F (j : ℕ) := (range Q).filter (fun α : ℕ => P ((α:ℝ)/Q+f j))
  let G (α : ℕ) := (range L).filter (fun j : ℕ => P ((α:ℝ)/Q+f j))
  have hl (j : ℕ) : 225*Q≤1000*(F j).card := by
    obtain ⟨S,hS,hsize,hs⟩ := hu (f j) (hf j)
    apply hsize.trans
    exact Nat.mul_le_mul_left _ (card_le_card (fun α ha => mem_filter.mpr ⟨hS ha,hs α ha⟩))
  have he : ∑ j∈range L, (F j).card = ∑ α∈range Q, (G α).card := by
    simp only [F,G,card_filter]
    rw [sum_comm]
  have h₁ := sum_le_sum (s:=range L) (fun j _ => hl j)
  have h₂ := sum_le_sum (s:=range Q) (fun α _ => ht ((α:ℝ)/Q))
  rw [sum_const,smul_eq_mul,card_range,← mul_sum,he] at h₁
  change ∑ α∈range Q, 9*(G α).card ≤ _ at h₂
  rw [sum_const,smul_eq_mul,card_range,← mul_sum] at h₂
  nlinarith only [h₁,h₂,Nat.mul_pos hQ.pos hL]

#check reject_shifts
#print axioms reject_shifts

end GB18.Ten
