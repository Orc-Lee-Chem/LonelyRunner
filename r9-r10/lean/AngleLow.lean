import AngleCarrier
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open PrimeBlockTools
variable {N p u : ℕ} {s : ℝ}

theorem low_cos (hN : 20 ≤ N) {j : ℕ} (hj : j ∈ arc N p s u)
    {r : ℤ} (hr : 10*|r|≤N) :
    4/5 ≤ (character p s (r*u) j).re := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  let x := (r:ℝ)*((u:ℝ)*((j+s)/p)-k)
  have hh : e x = character p s (r*u) j := by
    have he : e (x+((r*k:ℤ):ℝ)) = character p s (r*u) j := by
      unfold character x
      push_cast
      congr 1
      ring
    rwa [e_add,e_int,mul_one] at he
  rw [← hh,show (e x).re = Real.cos (x*(2*π)) by simp [e,Complex.exp_re]]
  apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x:=x*(2*π)))
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hx : |x| ≤ 1/10 := by
    unfold x
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans
    have hh' : 10*|(r:ℝ)|≤N := by exact_mod_cast hr
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hcos : |x*(2*π)| ≤ 63/100 := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
    have hle : 2*π ≤ 63/10 := by linarith [Real.pi_lt_d2]
    exact (mul_le_mul hx hle (by positivity) (by norm_num)).trans (by norm_num)
  nlinarith [sq_abs (x*(2*π)),pow_le_pow_left₀ (abs_nonneg _) hcos 2]

theorem low_carrier (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (hu : u.Coprime p) (hu' : ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*u → b=0)
    (s : ℝ) {r : ℤ} (hr : 10*|r|≤N) :
    30.5*(p:ℝ)*(20*N) ≤
      ∑ j ∈ range p, upper (20*N) 40 N p s u j * (character p s (r*u) j).re := by
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hlen := (eligibleGrid_card_bounds u p hu hp (show 0 ≤ 1/(N:ℝ) by positivity)
    (by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith) s).1
  let A := arc N p s u
  let f := upper (20*N) 40 N p s u
  have hf : ∑ j ∈ range p, f j = (p:ℝ)*(41*(20*N)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using mean_char hp (arc_grid hN).hm N s u hu'
  have hm : A ⊆ range p := filter_subset _ _
  have hbound :
      (∑ _j ∈ A, (20*(N:ℝ))^2*(9/5)) ≤
      ∑ j ∈ range p, (f j + f j * (character p s (r*u) j).re) := by
    apply (Finset.sum_le_sum (g:=fun j => f j + f j*(character p s (r*u) j).re) ?_).trans
    · apply Finset.sum_le_sum_of_subset_of_nonneg hm
      intro j _ _
      have hb := mul_nonneg (show 0 ≤ f j from upper_nonneg _ _ _ _ _ _ _) (base_cos (a:=r*u) p s j)
      linarith only [hb]
    intro j hj
    have he : (20*(N:ℝ))^2 ≤ f j := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using arc_lower (arc_grid hN) hj
    rw [show f j + f j*(character p s (r*u) j).re =
      f j * (1+(character p s (r*u) j).re) by ring]
    exact mul_le_mul he (by linarith [low_cos hN hj hr]) (by norm_num) ((sq_nonneg _).trans he)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,hf] at hbound
  change 2*(p:ℝ)*(1/(N:ℝ))-1 ≤ (A.card:ℝ) at hlen
  have hs := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (20*(N:ℝ))^2*(9/5) by positivity)
  rw [show (2*(p:ℝ)*(1/(N:ℝ))-1)*((20*N)^2*(9/5)) =
    (2*p-(N:ℝ))*720*N by field_simp; ring] at hs
  have hp' : (20*(N:ℝ))^2 ≤ p := by exact_mod_cast hbig
  have hh : 400*(N:ℝ)^2 ≤ p := by linarith only [hp']
  have hpp := mul_le_mul_of_nonneg_right hh hpos.le
  have hnn := mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ))
  change _ ≤ ∑ j ∈ range p, f j * _
  linarith only [hs,hbound,hpp,hnn,sq_nonneg (N:ℝ)]


#check low_cos
#print axioms low_cos
#check low_carrier
#print axioms low_carrier
end GB18.AngleGram
