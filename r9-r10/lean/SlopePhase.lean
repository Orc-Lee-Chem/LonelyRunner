import SlopeEnter

/-! The entering interval on the prime phase grid. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1050000
variable {p Q a b l α β : ℕ} {e d r t : ℤ} {S : Finset ℕ} {s : ℝ}

theorem slope_entry_nonzero (hp : 160000 ≤ p) (ha : 0<a) (hab : a≤b) (hb : b≤9)
    (hl : 100*b*l ≤ p) (h : slopeEntry p a b e d s l) : d ≠ 0 := by
  intro hd
  subst d
  obtain ⟨r,h₁,h₂⟩ := h
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero] at h₁ h₂
  have hpR : (0:ℝ)<p := by positivity
  have hlow : 0 < (r:ℝ) := by
    apply lt_of_mul_lt_mul_left _ hpR.le
    linarith only [h₂,mul_lt_mul_of_pos_left (slope_inner_room hp hb hl)
      (show (0:ℝ)<a by positivity),mul_nonneg (Nat.cast_nonneg b) hpR.le]
  have hupp : (r:ℝ) < 1 := by
    have hl' : 100*(b:ℝ)*l ≤ p := by exact_mod_cast hl
    have ha' : (a:ℝ) ≤ 9 := by exact_mod_cast (show a≤9 by omega)
    have hb' : (b:ℝ) ≤ 9 := by exact_mod_cast hb
    have hp' : (160000:ℝ) ≤ p := by exact_mod_cast hp
    have h₃ := mul_le_mul_of_nonneg_right ha' (mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)
      (show (0:ℝ) ≤ (l:ℝ)+1 by positivity))
    apply lt_of_mul_lt_mul_left _ hpR.le
    linarith only [h₁,h₃,hl',hb',hp',mul_le_mul_of_nonneg_right ha' hpR.le,
      mul_le_mul_of_nonneg_right hb' hpR.le]
  have : 0<r := by exact_mod_cast hlow
  have : r<1 := by exact_mod_cast hupp
  omega

theorem slope_phase_inj (hQ : Q.Prime) (he : |e|=1) (hd : |d| < Q) (hd' : d ≠ 0)
    (hα : α < Q) (hβ : β < Q) (hh : e*d*α-Q*r=e*d*β-Q*t) : α=β := by
  have hc : d.natAbs.Coprime Q := by
    apply (hQ.coprime_iff_not_dvd.mpr _).symm
    intro h
    have h' := Nat.le_of_dvd (show 0<d.natAbs by omega) h
    rw [← Int.natCast_natAbs] at hd
    omega
  have h₁ : (Q:ℤ) ∣ d*((α:ℤ)-β) := by
    refine ⟨e*(r-t),?_⟩
    linear_combination e*hh-(d*((α:ℤ)-β))*slope_sign_sq he
  have h₂ : (Q:ℤ) ∣ (α:ℤ)-β := by
    apply cancel_integer hc
    rw [Int.natCast_natAbs]
    rcases le_total 0 d with h|h
    · rwa [abs_of_nonneg h]
    · simpa [abs_of_nonpos h] using dvd_neg.mpr h₁
  have := Int.eq_zero_of_abs_lt_dvd h₂ (by rw [abs_lt]; omega)
  omega

theorem slope_phase_count (hp : 160000 ≤ p) (ha : 0<a) (hab : a≤b) (hb : b≤9)
    (hl : 100*b*l ≤ p) (hQ : Q.Prime) (he : |e|=1) (hd : |d| < Q) (hS : S ⊆ range Q) :
    p*(S.filter (fun α : ℕ => slopeEntry p a b e d (α/(Q:ℝ)) l)).card ≤
      p+a*b*Q*(3*l+1+(p/4000+1)) := by
  let B := S.filter (fun α : ℕ => slopeEntry p a b e d (α/(Q:ℝ)) l)
  by_cases hh : B.Nonempty
  · have hpR : (0:ℝ)<p := by positivity
    have hQR : (0:ℝ)<Q := by exact_mod_cast hQ.pos
    have h (α : ℕ) : ∃ r : ℤ, α ∈ B →
        -(a:ℝ)*b*(l+1)*Q ≤ (p:ℝ)*((((a:ℝ)+b)/20)*Q+((e*d*α-Q*r:ℤ):ℝ)) ∧
        (p:ℝ)*((((a:ℝ)+b)/20)*Q+((e*d*α-Q*r:ℤ):ℝ)) ≤
        (a:ℝ)*b*(2*l+((p/4000+1:ℕ):ℝ))*Q := by
      by_cases hα : α ∈ B
      · obtain ⟨r,h₁,h₂⟩ := (mem_filter.mp hα).2
        refine ⟨r,fun _ => ?_⟩
        have h₃ : (p:ℝ)*((((a:ℝ)+b)/20)*Q+((e*d*α-Q*r:ℤ):ℝ)) =
            (p:ℝ)*(((a:ℝ)+b)/20+(e:ℝ)*d*(α/(Q:ℝ))-r)*Q := by
          push_cast
          field_simp
          ring
        rw [h₃]
        exact ⟨mul_le_mul_of_nonneg_right h₁ hQR.le,mul_le_mul_of_nonneg_right h₂ hQR.le⟩
      · exact ⟨0,fun h => (hα h).elim⟩
    choose R hr using h
    let f := fun α : ℕ => e*d*α-Q*R α
    have hr' (α) (hα : α ∈ B) :
        -(a:ℝ)*b*(l+1)*Q ≤ (p:ℝ)*((((a:ℝ)+b)/20)*Q+f α) ∧
        (p:ℝ)*((((a:ℝ)+b)/20)*Q+f α) ≤
        (a:ℝ)*b*(2*l+((p/4000+1:ℕ):ℝ))*Q := hr _ hα
    obtain ⟨i,hi,hmin⟩ := exists_min_image B f hh
    obtain ⟨j,hj,hmax⟩ := exists_max_image B f hh
    have hcount : B.card ≤ (Icc (f i) (f j)).card := by
      apply card_le_card_of_injOn f
      · exact fun α hα => mem_Icc.mpr ⟨hmin _ hα,hmax _ hα⟩
      · intro α hα β hβ heq
        exact slope_phase_inj hQ he hd
          (slope_entry_nonzero hp ha hab hb hl (mem_filter.mp hα).2)
          (mem_range.mp (hS (mem_filter.mp hα).1))
          (mem_range.mp (hS (mem_filter.mp hβ).1)) (r:=R α) (t:=R β) heq
    have hcard : (B.card:ℤ) ≤ f j + 1 - f i := by
      have hh' := hmin _ hj
      have h' := Int.card_Icc_of_le (f i) (f j) (by omega)
      omega
    have hcard' : (B.card:ℝ) ≤ (f j:ℝ) + 1 - f i := by exact_mod_cast hcard
    have hsum : (p:ℝ)*B.card ≤
        (p:ℝ)+(a:ℝ)*b*Q*(3*l+1+((p/4000+1:ℕ):ℝ)) := by
      linarith only [(hr' i hi).1,(hr' j hj).2,mul_le_mul_of_nonneg_left hcard' hpR.le]
    change p*B.card ≤ _
    exact_mod_cast hsum
  · change p*B.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hh]

#check slope_entry_nonzero
#print axioms slope_entry_nonzero
#check slope_phase_inj
#print axioms slope_phase_inj
#check slope_phase_count
#print axioms slope_phase_count

end GB18.Multi
