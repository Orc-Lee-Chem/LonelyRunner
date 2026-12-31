import ProbeAverage

/-! A large triple intersection forces a representation of each velocity as
a combination of the other two, with coefficients in [-19,19]. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
open scoped Real Classical
set_option maxHeartbeats 850000

variable {p u v w : ℕ}

theorem arc_phase (s : ℝ) {j : ℕ} (hj : j ∈ arc 20 p s w) :
    (19:ℝ)/20 ≤ (e (phase p s w j)).re := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  rw [← phase_eq] at hk
  let z := phase p s w j-k
  have he : e (phase p s w j) = e z := by
    unfold z
    rw [sub_eq_add_neg,← Int.cast_neg,e_add,e_int,mul_one]
  rw [he,e_real]
  have hx : |z| ≤ 1/20 := by simpa [z] using hk
  have hh : |2*π*z| ≤ 22/70 := by
    rw [abs_mul,abs_of_pos (show 0<2*π by positivity)]
    exact le_trans (mul_le_mul (show 2*π ≤ 2*(22/7) by linarith [pi_upper]) hx
      (abs_nonneg _) (by norm_num)) (by norm_num)
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at ht
  linarith

theorem point_weight (s : ℝ) (j : ℕ) :
    (if j ∈ arc 20 p s u ∩ arc 20 p s v ∩ arc 20 p s w then (39:ℝ)/20 else 0) ≤
      W p s u v j + ((W p s u v j:ℂ)*e (phase p s w j)).re +
      39/20*(H p s u j * H p s v j * (1-W p s u v j)) := by
  obtain ⟨hl,hu⟩ := W_bounds p u v s j
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨hx,hy⟩ := mem_inter.mp ha
    have hh := one_le_mul_of_one_le_of_one_le (H_hit s hx) (H_hit s hy)
    linarith only [mul_le_mul_of_nonneg_left (arc_phase s hb) hl,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)]
  · have hh := mul_nonneg (mul_nonneg (H_nonneg p u s j) (H_nonneg p v s j)) (sub_nonneg.mpr hu)
    have hg : -1 ≤ (e (phase p s w j)).re := by rw [e_real]; exact Real.neg_one_le_cos _
    linarith only [hh,mul_le_mul_of_nonneg_left hg hl]

theorem triple_combo (hp : 0 < p) (h : free2 p 400 u v) (s : ℝ)
    (ht : 84*p < 10000*(arc 20 p s u ∩ arc 20 p s v ∩ arc 20 p s w).card) :
    smallCombo p u v w := by
  by_contra hc
  have hh := sum_le_sum (s:=range p) (fun j _ => point_weight (p:=p) (u:=u) (v:=v) (w:=w) s j)
  have hs : arc 20 p s u ∩ arc 20 p s v ∩ arc 20 p s w ⊆ range p :=
    fun _ hj => (mem_filter.mp (mem_inter.mp hj).2).1
  rw [sum_inter _ hs,sum_add_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,
    W_silent hp hc,zero_re,add_zero,W_total hp h] at hh
  have ht' : 84*(p:ℝ) < 10000*((arc 20 p s u ∩ arc 20 p s v ∩ arc 20 p s w).card:ℝ) :=
    by exact_mod_cast ht
  linarith only [ht',hh,W_loss hp h s,Nat.cast_nonneg (α:=ℝ) p]

end GB18.Band

