import ScaledLabels
import ScaledTally

/-! For moderate slopes the two ranges 1 and 2..7 for the number
of candidate levels per anchor block suffice for every N. -/
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p u v w a b : ℕ} {σ : ℤ}

theorem medium_lower (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 ≤ p)
    (hu : u.Coprime p) (hf : free2 p (20*N) u w)
    (hc : a.Coprime b) (hab : a ≤ b) (hb : N ≤ 2*b)
    (hb' : b < 4*N) (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (s : ℝ) :
    12*p < 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s w).card := by
  have hn : 0<N := by omega
  have hb₀ : 0<b := by omega
  have hbp : b.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd hb₀ hd
      nlinarith)).symm
  let n := (2*b)/N
  let q := (2*p)/(N*b)
  let H := p/(10*N^2)+1
  let O := ((arc N p s u ∩ arc N p s v) \ arc N p s w).card
  have hpq : 2*p < (q+1)*(N*b) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hn₁ : 1 ≤ n := (Nat.le_div_iff_mul_le hn).mpr (by simpa only [one_mul] using hb)
  have hn₂ : 2*b < (n+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hn₃ : n < 8 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have hH : 10*N^2*H ≤ p + 10*N^2 := by
    unfold H
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h (K : ℕ) (hK : 2*(a+b)<K*N) :
      (q+1)*n*N^2 ≤ (2*O+K*H+K+n)*N^2 := by
    have hD := slope_pair_tally hN hK hp.pos hu hc hb₀ hbp hσ hs s
    have hO := slope_difference hN hK hp.pos hu hc hb₀ (by omega) hσ hs hf s
    apply Nat.mul_le_mul_right
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (hD.trans (Nat.add_le_add_right hO _)) _
  change 12*p < 25*N^2*O
  by_cases h₁ : n=1
  · rw [h₁] at hn₂
    have hu := h 4 (by omega)
    have hv := Nat.mul_le_mul_left ((q+1)*N) (show b ≤ N by omega)
    rw [h₁] at hu
    linarith only [hu,hv,hpq,hH,hp']
  · have hn₄ : 4*b ≤ 3*n*N := by
      have := Nat.mul_le_mul_right N (show 2 ≤ n by omega)
      linarith only [this,hn₂]
    have hu := h 16 (by omega)
    have hv := Nat.mul_le_mul_left ((q+1)*N) hn₄
    have hw := Nat.mul_le_mul_right (N^2) (show n ≤ 7 by omega)
    linarith only [hu,hv,hw,hpq,hH,hp']

end GB18.Multi.Scaled
