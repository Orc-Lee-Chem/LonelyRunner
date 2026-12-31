import R9Doubling

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

def Good (x : ℝ) : Prop :=
  (∀ n : ℤ, 25/1000 < |10*x-n|) ∧ (∀ n : ℤ, 64/1000 < |11*x-n|) ∧
  (∀ n : ℤ, 7/1000 < |x-96/1000-n|) ∧ (∀ n : ℤ, 7/1000 < |x+96/1000-n|)

theorem rival_returns {x : ℝ} (hx : Good x) {h k a b : ℤ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hs : h+k ≤ 11)
    (hu : 0 < (h:ℝ)*x-a) (hu' : (h:ℝ)*x-a < 41/400)
    (hv : 0 < (b:ℝ)-k*x) (hv' : (b:ℝ)-k*x < 41/400) : False := by
  let U := (h:ℝ)*x-a
  let V := (b:ℝ)-k*x
  let J := h*b-k*a
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
  have k₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : (0:ℝ) < h := by linarith only [h₁]
  have k₀ : (0:ℝ) < k := by linarith only [k₁]
  have htot : (h:ℝ)+k ≤ 11 := by exact_mod_cast hs
  have he : (J:ℝ) = (k:ℝ)*U+h*V := by unfold J U V; push_cast; ring
  have hlo : 0 < (J:ℝ) := by rw [he]; exact add_pos (mul_pos k₀ hu) (mul_pos h₀ hv)
  have hhi : (J:ℝ) < 41/400*((h:ℝ)+k) := by
    unfold U V at he
    linarith only [he,mul_lt_mul_of_pos_left hu' k₀,mul_lt_mul_of_pos_left hv' h₀]
  have hi : (J:ℝ) < 2 := by linarith only [hhi,htot]
  have hj : J = 1 := by
    have : 0 < J := by exact_mod_cast hlo
    have : J < 2 := by exact_mod_cast hi
    omega
  rw [hj,Int.cast_one] at he hhi
  have hsum : (10:ℤ) ≤ h+k := by
    by_contra! hlt
    have hh : (h:ℝ)+k ≤ 9 := by exact_mod_cast (show h+k≤9 by omega)
    linarith only [hh,hhi]
  have near (m : ℝ) (heq : (h:ℝ)+k=m) (t : ℝ)
      (bad : t < |m*x-↑(a+b)|) (ht' : 41/400*m-1 ≤ h*t)
      (ht'' : 41/400*m-1 ≤ k*t) : False := by
    have hm : 0 < m := by linarith only [h₀,k₀,heq]
    have hdiff : m*x-↑(a+b) = U-V := by rw [← heq]; unfold U V; push_cast; ring
    rw [hdiff] at bad
    change U < 41/400 at hu'
    change V < 41/400 at hv'
    rcases lt_abs.mp bad with hp|hn
    · have h₁ := mul_lt_mul_of_pos_left hp h₀
      have h₂ := mul_lt_mul_of_pos_left hu' hm
      rw [← heq] at h₂ ht'
      linarith only [he,h₁,h₂,ht']
    · have h₁ := mul_lt_mul_of_pos_left hn k₀
      have h₂ := mul_lt_mul_of_pos_left hv' hm
      rw [← heq] at h₂ ht''
      linarith only [he,h₁,h₂,ht'']
  by_cases h10 : h+k=10
  · exact near 10 (by exact_mod_cast h10) (25/1000) (hx.1 _)
      (by linarith only [h₁]) (by linarith only [k₁])
  have h11 : h+k=11 := by omega
  by_cases hu1 : h=1
  · have hv10 : k=10 := by omega
    unfold U V at he
    rw [hu1,hv10] at he
    rw [hu1] at hu'
    rw [hv10] at hv'
    push_cast at he hu' hv'
    exact (hx.2.2.1 a).not_ge (by rw [abs_le]; constructor <;> linarith only [he,hu',hv'])
  by_cases hv1 : k=1
  · have hu10 : h=10 := by omega
    unfold U V at he
    rw [hv1,hu10] at he
    rw [hv1] at hv'
    rw [hu10] at hu'
    push_cast at he hu' hv'
    exact (hx.2.2.2 b).not_ge (by rw [abs_le]; constructor <;> linarith only [he,hu',hv'])
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  exact near 11 (by exact_mod_cast h11) (64/1000) (hx.2.1 _)
      (by linarith only [hh']) (by linarith only [hk'])

#check rival_returns
#print axioms rival_returns

end GB18.Drift
