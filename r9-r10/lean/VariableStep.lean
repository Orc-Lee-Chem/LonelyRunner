import R9Doubling

/- Two successive arbitrary affine phases. The pinned integer geometry
   follows R9Band, R9Two and ShiftRatio. Widths vary at each transition. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- D and L are input and output lengths measured in their own frequency
units. The gap-to-wings comparison here uses the fixed factor 10. -/
structure Step (q r D L : ℝ) : Prop where
  hq : 0 < q
  hr : 0 ≤ r
  hl : 0 < L
  hshort : L + 2*r ≤ 1
  htake : 2*(L+r) ≤ q*(1-2*r)
  hwing : L+2*(L+r) ≤ q*(q*D-2*r)
  hlower : 1+2*(L+r) ≤ q*(q*D)
  hgap : 22*r ≤ q*D
  hupper : 12*(L+r) ≤ 10

theorem variable_step {q r D L : ℝ} (s : Step q r D L) (c d u v X Y : ℝ)
    (hc : 0 < c) (hd : q*c ≤ d) (hwide : q*D ≤ c*(Y-X)) :
    ∃ A B : ℝ, X ≤ A ∧ B ≤ Y ∧ d*(B-A) = L ∧
      Band r c u A B ∧ Band r d v A B := by
  let a := 2*(L+r)/q
  have hq := s.hq
  have hr := s.hr
  have hl := s.hl
  have ha : q*a = 2*(L+r) := by unfold a; field_simp
  have ha' : 0 < a := by unfold a; positivity
  have hs : a + 2*r ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [ha,s.htake]
  have hh : L ≤ q*(q*D-a-2*r) := by linarith only [ha,s.hwing]
  have hw : 0 < q*D-a-2*r := pos_of_mul_pos_right (hl.trans_le hh) hq.le
  have hd' : 0 < d := (mul_pos hq hc).trans_le hd
  by_cases h : Slice r c u X Y a
  · obtain ⟨U,V,hU,hV,hUV,hb⟩ := h
    have hpos : 0 ≤ V-U := nonneg_of_mul_nonneg_right (ha'.le.trans hUV.ge) hc
    have hwd : 2*(L+r) ≤ d*(V-U) := by
      rw [← ha,← hUV,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd hpos
    obtain ⟨A,B,hA,hB,he,hb'⟩ := half_slice r d v U V (L+r) hd' hwd
      (by linarith only [s.hshort]) hr (by linarith only [hl,hr])
    rw [add_sub_cancel_right] at he
    exact ⟨A,B,hU.trans hA,hB.trans hV,he,band_inside hb hA hB,hb'⟩
  obtain ⟨n,h₀,h₁⟩ := pinned r c u X Y a hc (by linarith only [hw,hwide,hr]) hs h
  let P := ((n : ℝ)-r-u)/c
  let Q := ((n : ℝ)+r-u)/c
  have hP : c*P = (n : ℝ)-r-u := by unfold P; field_simp
  have hQ : c*Q = (n : ℝ)+r-u := by unfold Q; field_simp
  have hPX : q*D-a-2*r < c*(P-X) := by linarith only [hP,h₀,hwide]
  have hYQ : q*D-a-2*r < c*(Y-Q) := by linarith only [hQ,h₁,hwide]
  have hXP : X < P := sub_pos.mp (pos_of_mul_pos_right (hw.trans hPX) hc.le)
  have hQY : Q < Y := sub_pos.mp (pos_of_mul_pos_right (hw.trans hYQ) hc.le)
  have hPQ : P ≤ Q := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ,hr]
  have hb₀ : Band r c u X P := by
    apply gap_band _ _ _ _ _ (n-1) hc <;> push_cast <;> linarith only [h₁,hP,hs]
  have hb₁ : Band r c u Q Y := by
    apply gap_band _ _ _ _ _ n hc <;> linarith only [h₀,hQ,hs]
  by_cases hL : Slice r d v X P L
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hL
    exact ⟨A,B,hA,hB.trans (hPQ.trans hQY.le),he,band_inside hb₀ hA hB,hb⟩
  by_cases hR : Slice r d v Q Y L
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hR
    exact ⟨A,B,(hXP.le.trans hPQ).trans hA,hB,he,band_inside hb₁ hA hB,hb⟩
  have hwl : L ≤ d*(P-X) := by
    linarith only [hh,mul_lt_mul_of_pos_left hPX hq,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hXP.le)]
  have hwr : L ≤ d*(Y-Q) := by
    linarith only [hh,mul_lt_mul_of_pos_left hYQ hq,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hQY.le)]
  obtain ⟨l,hl₀,hl₁⟩ := pinned r d v X P L hd' hwl s.hshort hL
  obtain ⟨k,hk₀,hk₁⟩ := pinned r d v Q Y L hd' hwr s.hshort hR
  have hlow : (1 : ℝ) < (k : ℝ)-l := by
    have hxy := (hXP.le.trans hPQ).trans hQY.le
    linarith only [hl₁,hk₀,s.hlower,mul_le_mul_of_nonneg_left hwide hq.le,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy)]
  have hratio : 10*(Q-P) ≤ (P-X)+(Y-Q) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ,hwide,s.hgap]
  have hupp : (k : ℝ)-l < 2 := by
    linarith only [hl₀,hl₁,hk₀,hk₁,s.hupper,mul_le_mul_of_nonneg_left hratio hd'.le]
  have hlI : (1 : ℤ) < k-l := by exact_mod_cast hlow
  have huI : k-l < (2 : ℤ) := by exact_mod_cast hupp
  omega

#check variable_step
#print axioms variable_step

end GB18.Ratio
