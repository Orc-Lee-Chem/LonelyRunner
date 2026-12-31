import VariableChain

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- If a segment at the first frequency cannot retain 4/5 at a further
frequency, it contains a full gap of the middle frequency. -/
theorem gap_of_failure {a c d w u v X Y : ℝ} (hc : 0 < c) (hd : 9/5*c ≤ d)
    (hb : Band (1/20) a w X Y) (hw : c*(Y-X) = 81/50)
    (h : ¬ ∃ A B : ℝ, d*(B-A) = 4/5 ∧ Band (1/20) a w A B ∧
      Band (1/20) c u A B ∧ Band (1/20) d v A B) :
    ∃ n : ℤ, c*X+u ≤ n+1/20 ∧ (n:ℝ)+19/20 ≤ c*Y+u := by
  let n : ℤ := ⌊c*X+u-1/20⌋ + 1
  have hn : c*X + u-1/20 < (n : ℝ) := by
    unfold n
    push_cast
    exact Int.lt_floor_add_one _
  have hn' : (n : ℝ) ≤ c*X+u+19/20 := by
    unfold n
    push_cast
    linarith only [Int.floor_le (c*X+u-1/20)]
  refine ⟨n,by linarith only [hn],?_⟩
  by_contra! he
  have hd' : 0 < d := by linarith only [hc,hd]
  let P := ((n:ℝ)-1/20-u)/c
  let Q := ((n:ℝ)+1/20-u)/c
  have hP : c*P = (n:ℝ)-1/20-u := by unfold P; field_simp
  have hQ : c*Q = (n:ℝ)+1/20-u := by unfold Q; field_simp
  have hPX : 31/50 ≤ c*(P-X) := by linarith only [hP,he,hw]
  have hYQ : 31/50 ≤ c*(Y-Q) := by linarith only [hQ,hn',hw]
  have hXP : X ≤ P := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hPX]
  have hQY : Q ≤ Y := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hYQ]
  have hPQ : P ≤ Q := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ]
  have hb₀ : Band (1/20) c u X P := by
    apply gap_band _ _ _ _ _ (n-1) hc <;> push_cast <;> linarith only [hn',hP]
  have hb₁ : Band (1/20) c u Q Y := by
    apply gap_band _ _ _ _ _ n hc <;> linarith only [he,hQ]
  have hL : ¬ Slice (1/20) d v X P (4/5) := by
    rintro ⟨A,B,hA,hB,hAB,hb₂⟩
    exact h ⟨A,B,hAB,band_inside hb hA (hB.trans (hPQ.trans hQY)),band_inside hb₀ hA hB,hb₂⟩
  have hR : ¬ Slice (1/20) d v Q Y (4/5) := by
    rintro ⟨A,B,hA,hB,hAB,hb₂⟩
    exact h ⟨A,B,hAB,band_inside hb ((hXP.trans hPQ).trans hA) hB,band_inside hb₁ hA hB,hb₂⟩
  have hwl : 4/5 ≤ d*(P-X) := by
    linarith only [hPX,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hXP)]
  have hwr : 4/5 ≤ d*(Y-Q) := by
    linarith only [hYQ,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hQY)]
  obtain ⟨l,hl₀,hl₁⟩ := pinned _ _ _ _ _ _ hd' hwl (by norm_num) hL
  obtain ⟨k,hk₀,hk₁⟩ := pinned _ _ _ _ _ _ hd' hwr (by norm_num) hR
  have hlow : (1 : ℝ) < (k : ℝ)-l := by
    have hxy := (hXP.trans hPQ).trans hQY
    linarith only [hl₁,hk₀,hw,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy)]
  have hratio : 15*(Q-P) ≤ (P-X)+(Y-Q) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ,hw]
  have hupp : (k : ℝ)-l < 2 := by
    linarith only [hl₀,hl₁,hk₀,hk₁,mul_le_mul_of_nonneg_left hratio hd'.le]
  have hlI : (1 : ℤ) < k-l := by exact_mod_cast hlow
  have huI : k-l < (2 : ℤ) := by exact_mod_cast hupp
  omega

#check gap_of_failure
#print axioms gap_of_failure

end GB18.Ratio
