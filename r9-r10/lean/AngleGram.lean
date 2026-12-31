import FibreGrid
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


variable {I : Type*} {p : ℕ}

theorem norm_block (J : Finset I) (F : ℕ → ℝ) (z : I → ℕ → ℂ)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∑ t ∈ range p, F t * (z i t * conj (z j t)).re = 0)
    (hu : ∀ i ∈ J, ∀ t, z i t * conj (z i t) = 1) :
    ∑ t ∈ range p, F t * ‖∑ i ∈ J, z i t‖^2 =
      (J.card:ℝ) * ∑ t ∈ range p, F t := by
  have he (t : ℕ) :
      F t * ‖∑ i ∈ J, z i t‖^2 =
      ∑ i ∈ J, ∑ j ∈ J, F t * (z i t * conj (z j t)).re := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj,map_sum,Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
    simp only [Finset.mul_sum,Complex.re_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hx (i : I) (hi : i ∈ J) :
      (∑ t ∈ range p, ∑ j ∈ J, F t * (z i t * conj (z j t)).re) =
        ∑ t ∈ range p, F t := by
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i hi]
    · simp only [hu i hi,Complex.one_re,mul_one]
    · exact fun j hj h => hd i hi j hj (Ne.symm h)
  rw [Finset.sum_congr rfl hx,Finset.sum_const,nsmul_eq_mul]

theorem orthogonal_bound (J : Finset I) (F : ℕ → ℝ) (z : I → ℕ → ℂ)
    (hp : ∀ t ∈ range p, 0 ≤ F t)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∑ t ∈ range p, F t * (z i t * conj (z j t)).re = 0)
    (hu : ∀ i ∈ J, ∀ t, z i t * conj (z i t) = 1)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i ∈ J, B ≤ ∑ t ∈ range p, F t * (z i t).re) :
    J.card*B^2 ≤ (∑ t ∈ range p, F t)^2 := by
  let Z (t : ℕ) := ∑ i ∈ J, z i t
  have hl : (J.card:ℝ)*B ≤ ∑ t ∈ range p, F t * (Z t).re := by
    have hx := Finset.sum_le_sum h
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at hx
    simpa only [Z,Complex.re_sum,Finset.mul_sum] using hx
  have hc := sum_mul_sq_le_sq_mul_sq (range p) (fun t => √(F t))
    (fun t => √(F t)*(Z t).re)
  have he (t : ℕ) (ht : t ∈ range p) :
      √(F t)*(√(F t)*(Z t).re) = F t*(Z t).re := by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hp t ht)]
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl (fun t ht => Real.sq_sqrt (hp t ht))] at hc
  have hn : (∑ t ∈ range p, (√(F t)*(Z t).re)^2) ≤ J.card * ∑ t ∈ range p, F t := by
    rw [← norm_block J F z hd hu]
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_pow,Real.sq_sqrt (hp t ht)]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm (Z t)) 2) (hp t ht)
  have hlt := (pow_le_pow_left₀ (by positivity) hl 2).trans (hc.trans
    (mul_le_mul_of_nonneg_left hn (Finset.sum_nonneg hp)))
  rcases eq_or_ne J.card 0 with h0|h0
  · simp only [h0,Nat.cast_zero,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<J.card by exact_mod_cast Nat.pos_of_ne_zero h0)
  linarith only [hlt]


#check norm_block
#print axioms norm_block
#check orthogonal_bound
#print axioms orthogonal_bound
end GB18.AngleGram
