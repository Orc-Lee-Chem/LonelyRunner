import TenSampling
import TenHeight

/-! A single fixed pair of drifts excludes every coefficient from 9
through 38, including the fixed tangencies at 19. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D : ℤ} {s : ℝ}

theorem dense_card (h : Dense A b D) (hc : A.card≤10) (hb : 2≤b) :
    A.card=10 := by
  obtain ⟨s,⟨T⟩⟩ := frequent_witness h
  obtain ⟨hN,_,hvis⟩ := one_turn T hc hb
  rw [← hvis,card_image_iff.mpr T.inj,card_range,hN]

theorem close_projection (T : Tour A b D s) (hc : A.card≤10) (hb : 9≤b)
    {a c : ℤ} (ha : a∈A) (hmem : c∈A) :
    ∃ n : ℤ, |((10*(a-c):ℤ):ℝ)*s-n| < 0.112 := by
  obtain ⟨hN,_,hvis⟩ := one_turn T hc (by omega)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hvis.symm ▸ ha : a∈(range T.N).image T.w)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hvis.symm ▸ hmem : c∈(range T.N).image T.w)
  have hi' : i<10 := hN ▸ mem_range.mp hi
  have hj' : j<10 := hN ▸ mem_range.mp hj
  have hh := height_spread T hc (by omega) hi' hj'
  let n : ℤ := 10*(T.z i-T.z j)+i-j
  have he : height T i-height T j =
      (b:ℝ)*(((10*(T.w i-T.w j):ℤ):ℝ)*s-n) := by
    unfold n height score offset balance
    push_cast
    ring
  have hlt : |height T i-height T j| < (b:ℝ)*0.112 := by
    by_cases h : b=19
    · have h₁ : (b:ℝ)=19 := by exact_mod_cast h
      linarith only [hh.1,h₁]
    · have h₁ : (9:ℝ)≤b := by exact_mod_cast hb
      linarith only [hh.2 h,h₁]
  have hb' : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  rw [he,abs_mul,abs_of_pos hb'] at hlt
  exact ⟨n,(mul_lt_mul_iff_right₀ hb').mp hlt⟩

theorem exclude_middle (h : Dense A b D) (hc : A.card≤10) (hb : 9≤b) : False := by
  have he := dense_card h hc (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨c,hm,hne⟩ := exists_mem_ne (show 1<A.card by omega) a
  obtain ⟨s,⟨T⟩,hfar⟩ := frequent_avoids h (d:=10*(a-c)) (by omega) 0
  obtain ⟨n,hn⟩ := close_projection T hc hb ha hm
  exact hn.not_ge (by simpa using (hfar n).le)

#check dense_card
#print axioms dense_card
#check close_projection
#print axioms close_projection
#check exclude_middle
#print axioms exclude_middle

end GB18.Ten
