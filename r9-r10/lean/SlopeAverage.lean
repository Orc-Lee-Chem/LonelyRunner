import SlopeBudget
import SlopeOuterCost

/-! An unconditional per-pair estimate, averaged on any sufficiently large
subset of the prime phase grid. The bound also covers zero drift. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1000000
variable {p Q u v w a b : ℕ} {e σ d : ℤ} {S : Finset ℕ}

theorem slope_side_average (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (ha : 0<a) (hab : a≤b) (hb : b≤9) (hc : a.Coprime b)
    (he : |e|=1) (hσ : |σ|=1) (hs : (b:ℤ)*σ*v=(a:ℤ)*u+p*d)
    (hQ : Q.Prime) (hQ' : 1000000 ≤ Q) (hd : |d| < Q)
    (hS : S ⊆ range Q) (hS' : 234*Q ≤ 1000*S.card) :
    1000000*(∑ α ∈ S, (outerSide p ((α:ℝ)/Q) u v e).card) ≤
      1000000*(∑ α ∈ S, (innerSide p ((α:ℝ)/Q) u v w e).card) + 675*p*S.card := by
  have h := sum_le_sum (s:=S) (fun (α : ℕ) _ =>
    slope_outer_small hp hp' hu hf hc hab (by omega) hb he hσ hs ((α:ℝ)/Q))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  have ht := slope_entry_cost hp' ha hab hb hc hQ hQ' he hd hS hS'
  omega

theorem slope_average_uncapped (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (ha : 0<a) (hab : a≤b) (hb : b≤81) (hc : a.Coprime b)
    (hσ : |σ|=1) (he : (b:ℤ)*σ*v=(a:ℤ)*u+p*d)
    (hQ : Q.Prime) (hQ' : 1000000 ≤ Q) (hd : |d| < Q)
    (hS : S ⊆ range Q) (hS' : 234*Q ≤ 1000*S.card) :
    1000000*(∑ α ∈ S, (outer p ((α:ℝ)/Q) u ∩ arc 20 p ((α:ℝ)/Q) v).card) ≤
      1000000*(∑ α ∈ S, ((arc 20 p ((α:ℝ)/Q) u ∩ arc 20 p ((α:ℝ)/Q) v) \
        arc 20 p ((α:ℝ)/Q) w).card) + 1350*p*S.card := by
  by_cases hb' : 10≤b
  · have h := sum_le_sum (s:=S) (fun (α : ℕ) _ =>
      slope_outer_medium hp hp' hu hf hc hab hb' hb hσ
        (show (p:ℤ) ∣ (b:ℤ)*σ*v-a*u from ⟨d,by omega⟩) ((α:ℝ)/Q))
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,mul_comm S.card] at h
    exact h
  have h₁ := slope_side_average hp hp' hu hf ha hab (by omega) hc
    (e:=1) (by norm_num) hσ he hQ hQ' hd hS hS'
  have h₂ := slope_side_average hp hp' hu hf ha hab (by omega) hc
    (e:= -1) (by norm_num) hσ he hQ hQ' hd hS hS'
  have ho := sum_le_sum (s:=S) (fun (α : ℕ) _ => slope_outer_split hp.pos ((α:ℝ)/Q) u v)
  have hi := sum_le_sum (s:=S) (fun (α : ℕ) _ => slope_inner_split p ((α:ℝ)/Q) u v w)
  rw [sum_add_distrib] at ho hi
  linarith only [h₁,h₂,ho,hi]

#check slope_side_average
#print axioms slope_side_average
#check slope_average_uncapped
#print axioms slope_average_uncapped

end GB18.Multi
