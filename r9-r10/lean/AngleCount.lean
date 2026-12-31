import FibreGrid
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


variable {I : Type*} {p : ℕ}

theorem norm_incidence (J : Finset I) (F : ℕ → ℝ) (z : I → ℕ → ℂ)
    (w : I → I → ℝ)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∑ t ∈ range p, F t * (z i t * conj (z j t)).re ≤ w i j)
    (hz : ∀ i ∈ J, w i i = 0)
    (hu : ∀ i ∈ J, ∀ t, z i t * conj (z i t) = 1) :
    ∑ t ∈ range p, F t * ‖∑ i ∈ J, z i t‖^2 ≤
      (J.card:ℝ) * (∑ t ∈ range p, F t) + ∑ i ∈ J, ∑ j ∈ J, w i j := by
  have he (t : ℕ) :
      F t * ‖∑ i ∈ J, z i t‖^2 =
      ∑ i ∈ J, ∑ j ∈ J, F t * (z i t * conj (z j t)).re := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj,map_sum,Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
    simp only [Finset.mul_sum,Complex.re_sum]
  simp_rw [he]
  rw [Finset.sum_comm,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.sum_comm]
  have hh : (∑ j ∈ J, if i=j then ∑ t ∈ range p, F t else 0) =
      ∑ t ∈ range p, F t := by simp [hi]
  rw [← hh,←sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hij : i=j
  · subst j
    simp only [hu i hi,Complex.one_re,mul_one,ite_true,hz i hi,add_zero,le_refl]
  rw [if_neg hij,zero_add]
  exact hd i hi j hj hij

theorem weighted_bound (J : Finset I) (F : ℕ → ℝ) (z : I → ℕ → ℂ)
    (hp : ∀ t ∈ range p, 0 ≤ F t)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i ∈ J, B ≤ ∑ t ∈ range p, F t * (z i t).re) :
    ((J.card:ℝ)*B)^2 ≤ (∑ t ∈ range p, F t) *
      ∑ t ∈ range p, F t * ‖∑ i ∈ J, z i t‖^2 := by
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
  apply (pow_le_pow_left₀ (by positivity) hl 2).trans
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hp)
  apply Finset.sum_le_sum
  intro t ht
  rw [mul_pow,Real.sq_sqrt (hp t ht)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_re_le_norm (Z t)) 2) (hp t ht)

theorem count_budget {N m q C : ℝ} (hT : 0 ≤ 41*m-20*N)
    (hp : 0<q) (hc : 0≤C) (hm : 5*m≤3*N) (hn : 0≤m)
    (hd : 2*m*N ≤ 29*q) (hf : 4*m*C≤5*q^2) :
    (41*m-20*N)*(q*(41*m-20*N)+41*C) < (q*30.5)^2 := by
  let T := 41*m-20*N
  have ht : T ≤ 23/3*m := by unfold T; linarith
  have hu : T ≤ 23/5*N := by unfold T; linarith
  have hx : T*T ≤ (23/3*m)*(23/5*N) :=
    mul_le_mul ht hu hT (by positivity)
  have hy : T*T ≤ 529*29/30*q := by linarith only [hx,hd]
  change T * (q*T+41*C) < _
  linarith only [mul_le_mul_of_nonneg_right hy hp.le,
    mul_le_mul_of_nonneg_right ht hc,hf,sq_pos_of_pos hp]


#check norm_incidence
#print axioms norm_incidence
#check weighted_bound
#print axioms weighted_bound
#check count_budget
#print axioms count_budget
end GB18.AngleGram
