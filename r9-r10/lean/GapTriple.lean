import GapCollision
import GapWings

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- Two test windows inside the safe set of the first frequency. -/
theorem two_windows (a c w : ℝ) (ha : 0 < a) (hc : 9/5*a ≤ c) :
    ∃ X Y X' Y' : ℝ, Band (1/20) a w X Y ∧ Band (1/20) a w X' Y' ∧
      c*(Y-X) = 81/50 ∧ c*(Y'-X') = 81/50 ∧
      1 ≤ c*(X'-X) ∧ c*(X'-X) ≤ 3 := by
  have hc' : 0 < c := by linarith only [hc,ha]
  obtain ⟨X,Z,hX,hXZ,hb⟩ := initial_band a w (1/20) ha 0
  have ht : 0 < Z-X := pos_of_mul_pos_right
    (by linarith only [hXZ] : 0 < a*(Z-X)) ha.le
  let L := (81/50)/c
  have hL : c*L = 81/50 := by unfold L; field_simp
  have hleft : X+L ≤ Z := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hXZ,hL,mul_le_mul_of_nonneg_right hc ht.le]
  by_cases he : 3*a ≤ c
  · let H := 1/c
    have hH : c*H = 1 := by unfold H; field_simp
    have hright : X+H+L ≤ Z := by
      apply (mul_le_mul_iff_right₀ hc').mp
      linarith only [hXZ,hH,hL,mul_le_mul_of_nonneg_right he ht.le]
    have hstart : X ≤ X+H := by
      apply (mul_le_mul_iff_right₀ hc').mp
      linarith only [hH]
    exact ⟨X,X+L,X+H,X+H+L,band_inside hb le_rfl hleft,band_inside hb hstart hright,
      by linarith only [hL],by linarith only [hL],by linarith only [hH],by linarith only [hH]⟩
  obtain ⟨X',Z',hX',hXZ',hb'⟩ := initial_band a w (1/20) ha 1
  have ht' : 0 < Z'-X' := pos_of_mul_pos_right
    (by linarith only [hXZ'] : 0 < a*(Z'-X')) ha.le
  have hright : X'+L ≤ Z' := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hXZ',hL,mul_le_mul_of_nonneg_right hc ht'.le]
  have hx : a*(X'-X) = 1 := by
    push_cast at hX hX'
    linarith only [hX,hX']
  have hh : 0 ≤ X'-X := nonneg_of_mul_nonneg_right (by rw [hx]; norm_num : 0 ≤ a*(X'-X)) ha
  exact ⟨X,X+L,X',X'+L,band_inside hb le_rfl hleft,band_inside hb' le_rfl hright,
    by linarith only [hL],by linarith only [hL],
    by linarith only [hx,mul_le_mul_of_nonneg_right hc hh],
    by linarith only [hx,mul_le_mul_of_nonneg_right (le_of_not_ge he) hh]⟩

/-- Two or three frequencies can initiate a chain with width 4/5.
For this three-frequency result the first gap is free to vary. -/
theorem first_triple (a c d w u v : ℝ) (ha : 0 < a) (hc : 9/5*a ≤ c) (hd : 9/5*c ≤ d) :
    ∃ A B : ℝ, d*(B-A) = 4/5 ∧ Band (1/20) a w A B ∧
      Band (1/20) c u A B ∧ Band (1/20) d v A B := by
  have hc' : 0 < c := by linarith only [hc,ha]
  by_contra h
  obtain ⟨X,Y,X',Y',hb,hb',hw,hw',hlo,hhi⟩ := two_windows a c w ha hc
  obtain ⟨n,hn,hn'⟩ := gap_of_failure hc' hd hb hw h
  obtain ⟨k,hk,hk'⟩ := gap_of_failure hc' hd hb' hw' h
  have h₁ : 1 ≤ k-n := by
    have h₁' : (0:ℝ) < (k:ℝ)-n := by linarith only [hk,hn',hw,hlo]
    have : (0:ℤ) < k-n := by exact_mod_cast h₁'
    omega
  have h₃ : k-n ≤ 3 := by
    have h₃' : (k:ℝ)-n < 4 := by linarith only [hk',hn,hw',hhi]
    have : k-n < 4 := by exact_mod_cast h₃'
    omega
  obtain ⟨U,V,hu,huv,huv'⟩ := initial_band c u (1/20) hc' n
  obtain ⟨U',V',hu',huv₂,huv₂'⟩ := initial_band c u (1/20) hc' k
  have hU : X ≤ U := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hn,hu]
  have hV : V ≤ Y := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hn',hu,huv]
  have hU' : X' ≤ U' := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hk,hu']
  have hV' : V' ≤ Y' := by
    apply (mul_le_mul_iff_right₀ hc').mp
    linarith only [hk',hu',huv₂]
  have hs := gap_collision (v:=v) (X:=U) (Y:=V) (X':=U') (Y':=V') hc' hd
    (by linarith only [huv]) (by linarith only [huv₂])
    (h:=k-n) (by push_cast; linarith only [hu',hu]) h₁ h₃
  rcases hs with ⟨A,B,hA,hB,hAB,hb₂⟩|⟨A,B,hA,hB,hAB,hb₂⟩
  · exact h ⟨A,B,hAB,band_inside hb (hU.trans hA) (hB.trans hV),band_inside huv' hA hB,hb₂⟩
  · exact h ⟨A,B,hAB,band_inside hb' (hU'.trans hA) (hB.trans hV'),band_inside huv₂' hA hB,hb₂⟩

#check two_windows
#print axioms two_windows
#check first_triple
#print axioms first_triple

end GB18.Ratio
