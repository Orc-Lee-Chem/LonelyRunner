import FibreCriterion

/-! Sharpness of the lower cutoff for a positive three-arc estimate with
arbitrary shift. For every sufficiently large odd prime take 1, p+9, 409.
The first two arcs are disjoint at phase 1/2, including their endpoints. -/
namespace GB18.Review
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 900000
variable {p : ℕ}

theorem first_strict_half (hp : p.Prime) (hp' : 200000 ≤ p) (j : ℕ) (k : ℤ)
    (h : |((j:ℝ)+1/2)/p-k| ≤ 1/20) : |((j:ℝ)+1/2)/p-k| < 1/20 := by
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  by_contra! h'
  have he := le_antisymm h h'
  have ht : (20:ℝ)*j+10-20*p*k=p ∨ (20:ℝ)*j+10-20*p*k=-(p:ℝ) := by
    rcases le_total 0 (((j:ℝ)+1/2)/p-k) with hh|hh
    · rw [abs_of_nonneg hh] at he
      left
      field_simp at he
      linarith only [he]
    · rw [abs_of_nonpos hh] at he
      right
      field_simp at he
      linarith only [he]
  have ht' : (20:ℤ)*j+10-20*p*k=p ∨ (20:ℤ)*j+10-20*p*k=-(p:ℤ) := by exact_mod_cast ht
  rw [mul_assoc 20 (p:ℤ) k] at ht'
  rcases ht' with ht'|ht' <;> omega

theorem zero_pair_half (hp : p.Prime) (hp' : 200000 ≤ p) :
    arc 20 p (1/2) 1 ∩ arc 20 p (1/2) (p+9) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
  obtain ⟨_,k,hk⟩ := mem_filter.mp h₁
  obtain ⟨_,l,hl⟩ := mem_filter.mp h₂
  have hx := abs_lt.mp (first_strict_half hp hp' j k (by simpa using hk))
  have hy : |((p:ℝ)+9)*((j+1/2)/p)-l| ≤ 1/20 := by simpa using hl
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have he : ((p:ℝ)+9)*((j+1/2)/p)-l =
      9*(((j:ℝ)+1/2)/p-k)+(j+1/2+9*k-l) := by field_simp; ring
  rw [he] at hy
  have hz : (0:ℝ)<l-j-9*k ∧ (l:ℝ)-j-9*k<1 := by
    constructor <;> linarith only [hx.1,hx.2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hz' : (0:ℤ)<l-j-9*k ∧ (l:ℤ)-j-9*k<1 := by exact_mod_cast hz
  omega

theorem nine_cutoff (hp : p.Prime) (hp' : 200000 ≤ p) :
    ¬p ∣ 1 ∧ ¬p ∣ p+9 ∧ ¬p ∣ 409 ∧
    free2 p 400 1 409 ∧ free2 p 400 ((p+9:ℕ):ℤ) 409 ∧
    free2 p 9 1 ((p+9:ℕ):ℤ) ∧ ¬free2 p 10 1 ((p+9:ℕ):ℤ) ∧
    ((arc 20 p (1/2) 1 ∩ arc 20 p (1/2) (p+9)) \ arc 20 p (1/2) 409).card = 0 := by
  have h₁ : ¬p ∣ 1 := by intro h; have := Nat.le_of_dvd (by decide : 0<1) h; omega
  have h₂ : ¬p ∣ p+9 := by
    intro h
    have h' : p ∣ 9 := (Nat.dvd_add_right (dvd_refl p)).mp h
    have := Nat.le_of_dvd (by decide : 0<9) h'
    omega
  have h₃ : ¬p ∣ 409 := by intro h; have := Nat.le_of_dvd (by decide : 0<409) h; omega
  refine ⟨h₁,h₂,h₃,?_,?_,?_,?_,by rw [zero_pair_half hp hp']; simp⟩
  · intro a b ha hb hd
    rw [abs_lt] at ha hb
    rw [mul_one] at hd
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    omega
  · intro a b ha hb hd
    rw [abs_lt] at ha hb
    have he : (p:ℤ) ∣ 9*a+409*b := by
      convert dvd_sub hd (dvd_mul_left (p:ℤ) a) using 1
      push_cast
      ring
    have ht := Int.eq_zero_of_abs_lt_dvd he (by rw [abs_lt]; omega)
    have hh : (409:ℤ) ∣ a := ⟨-91*b-2*a,by linarith only [ht]⟩
    have := Int.eq_zero_of_abs_lt_dvd hh (by rw [abs_lt]; omega)
    omega
  · intro a b ha hb hd
    rw [abs_lt] at ha hb
    have he : (p:ℤ) ∣ a+9*b := by
      convert dvd_sub hd (dvd_mul_left (p:ℤ) b) using 1
      push_cast
      ring
    have := Int.eq_zero_of_abs_lt_dvd he (by rw [abs_lt]; omega)
    omega
  · intro h
    have hh := (h (-9) 1 (by norm_num) (by norm_num)
      (by push_cast; ring_nf; exact dvd_refl _)).1
    omega

#check first_strict_half
#print axioms first_strict_half
#check zero_pair_half
#print axioms zero_pair_half
#check nine_cutoff
#print axioms nine_cutoff

end GB18.Review
