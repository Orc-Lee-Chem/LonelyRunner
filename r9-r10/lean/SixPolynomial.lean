import SixScale

/-! A real polynomial certificate for bounds on N² |H| / p.
The target z represents an unnormalised numerator, so that the conclusion
is z / N² < N² |H| / p. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1500000

def polyTest (n m q z : ℝ) : Prop :=
  (2*q+3-3*m)*z ≤ n^2*(2*(2432079/640000)*q - 3*n*(2*m-n) - 3*m/400)

theorem poly_mono {n m M r q z : ℝ}
    (hm : m ≤ M) (hq : r*(m-r) ≤ q) (hz : z ≤ 2432079/640000*n^2)
    (hr : 2*r*(2432079/640000*n^2-z)+3*z ≤ 6*n^3+3*n^2/400)
    (h : polyTest n M (r*(M-r)) z) : polyTest n m q z := by
  unfold polyTest at *
  linarith only [h,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hz)]

theorem poly_of_sides {n m M r a b z : ℝ}
    (hm : m ≤ M) (hsize : a+b=m) (ha : r ≤ a) (hb : r ≤ b)
    (hz : z ≤ 2432079/640000*n^2)
    (hr : 2*r*(2432079/640000*n^2-z)+3*z ≤ 6*n^3+3*n^2/400)
    (h : polyTest n M (r*(M-r)) z) : polyTest n m (a*b) z := by
  refine poly_mono hm ?_ hz hr h
  rw [← hsize]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem poly_to_gain {n m q d p F C H z : ℝ}
    (hn : 20 ≤ n) (hp : 400*n^2 < p) (hm : 0 < m)
    (hd : d + 3*m = 2*q+3) (hd' : 0 ≤ d) (hq : 0 ≤ q)
    (hF : 2432079*p ≤ 640000*n^2*F) (hC : n*C ≤ 2*p+n)
    (hc : 2*(q*F)+3*p ≤ 3*(m*C)+d*H)
    (ht : polyTest n m q z) : z*p < n^4*H := by
  have hn' : 0<n := by linarith
  have hp' : 0<p := by linarith [sq_nonneg n]
  have h₁ : p*(2*(2432079/640000)*q-3*n*(2*m-n)-3*m/400) < n^2*d*H := by
    linarith only [mul_le_mul_of_nonneg_left hF hq,
      mul_le_mul_of_nonneg_left hC (mul_nonneg hn'.le hm.le),
      mul_le_mul_of_nonneg_left hc (sq_nonneg n),
      mul_lt_mul_of_pos_left hp hm]
  unfold polyTest at ht
  by_contra! hu
  linarith only [mul_le_mul_of_nonneg_left ht hp'.le,
    mul_lt_mul_of_pos_left h₁ (show 0<n^2 by positivity),
    mul_le_mul_of_nonneg_left hu hd',congrArg (fun t => t*(z*p)) hd]

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))} {z : ℝ}

theorem vertical_poly (hN : 20 ≤ N) (hp : p.Prime)
    (hU : A ∪ B = units p v) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v)
    (ht : polyTest N ((A.card:ℝ)+B.card) ((A.card:ℝ)*B.card) z) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    z*p < (N:ℝ)^4*H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  have hpp := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  obtain ⟨hc,hsub⟩ := vertical_integral hN hp hU hz h hf
  have hC : N*singleMax N p ≤ 2*p+N := Nat.mul_div_le _ _
  refine ⟨?_,hsub⟩
  apply poly_to_gain (d:=defect A.card B.card) (F:=pairMin N p) (C:=singleMax N p)
    (by exact_mod_cast hN) (by exact_mod_cast hpp) (by positivity) _ (by positivity)
    (by positivity) _ (by exact_mod_cast hC) _ ht
  · exact_mod_cast (show defect A.card B.card+3*(A.card+B.card) = 2*(A.card*B.card)+3 by
      rw [defect_eq_full ha hb,mul_assoc])
  · exact_mod_cast pairMin_round hN p
  · exact_mod_cast hc

end GB18.Multi
