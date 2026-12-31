import SixCount

namespace GB18.Multi
open Finset
set_option maxHeartbeats 2500000

theorem gain_arithmetic {N p a b d H : ℕ}
    (hN : 20 ≤ N) (hp : 400*N^2 < p)
    (hm : 5*(a+b)+d = 3*N) (hd : 1 ≤ d) (hd' : d ≤ 5)
    (ha : N ≤ 5*a) (hb : N ≤ 5*b)
    (hu : 4864158*a*b*p+1920000*N^2*p ≤
        1920000*N*(a+b)*(2*p+N)+1280000*N^2*a*b*H) :
    (32079*N+3600000*d)*p < 640000*N^3*H + 18000*p := by
  have hab : 2*N^2 ≤ 25*a*b+N*d := by
    linarith only [congrArg (fun t => N*t) hm,
      show 5*N*(a+b) ≤ 25*a*b+N^2 by nlinarith]
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 3600000*d ≤ 2400000*N+18000 by omega)
  have hcost : 960000*N^3*(a+b) < 1440*N^2*p := by
    linarith only [Nat.mul_lt_mul_of_pos_left hp (show 0 < N^2 by positivity),
      Nat.mul_le_mul_left (N^3) (show 5*(a+b) ≤ 3*N by omega)]
  have hprod :
      192000*N^3+1440*N^2+3600000*d*a*b ≤
      384000*d*N^2+(2400000*N+18000)*a*b := by
    linarith only [Nat.mul_le_mul_left w hab,
      congrArg (fun t => t*(2*N^2)) hw,
      congrArg (fun t => t*(25*a*b+N*d)) hw,
      Nat.mul_le_mul_left (N*d) hd, Nat.zero_le (N*d)]
  by_contra! h
  linarith only [Nat.mul_le_mul_left (a*b) h, Nat.mul_le_mul_left N hu,
    Nat.mul_le_mul_left p hprod, hcost, congrArg (fun t => t*(N^2*p)) hm]

theorem many_heavy_gain {N p a b : ℕ} {X Y : ℕ → ℕ}
    (hN : 20 ≤ N) (hp : 400*N^2 < p)
    (hm : a+b = N-1-2*N/5) (ha : N ≤ 5*a) (hb : N ≤ 5*b)
    (hx : ∀ j < p, X j ≤ a) (hy : ∀ j < p, Y j ≤ b)
    (hc : ∀ j < p, 1 ≤ X j + Y j)
    (hs : N * (∑ j ∈ range p, (X j + Y j)) ≤ (a+b)*(2*p+N))
    (ht : 2432079*a*b*p ≤ 640000*N^2*(∑ j ∈ range p, X j * Y j)) :
    (32079*N+3600000*(3*N-5*(a+b)))*p <
        640000*N^3*(heavy p X Y).card + 18000*p ∧
    heavy p X Y ⊆ six p X Y := by
  refine ⟨gain_arithmetic hN hp (by omega) (by omega) (by omega) ha hb ?_,heavy_subset hc⟩
  have hd : defect a b ≤ 2*a*b := by unfold defect; omega
  linarith only [ht,Nat.mul_le_mul_left (1920000*N) hs,
    Nat.mul_le_mul_left (640000*N^2) (sum_cap hx hy hc),
    Nat.mul_le_mul_left (640000*N^2*(heavy p X Y).card) hd]

end GB18.Multi
