import VariableChain

/- Instead of propagating an interval of a predetermined first period,
retain two distinct complete gaps and compare their obstructions. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- Of two whole gaps of the previous frequency whose index distance
is one, two or three, one retains at least 4/5 at the next frequency. -/
theorem gap_collision {c d v X Y X' Y' : ℝ} {h : ℤ} (hc : 0 < c) (hd : 9/5*c ≤ d)
    (hw : c*(Y-X) = 9/10) (hw' : c*(Y'-X') = 9/10)
    (hx : c*(X'-X) = (h:ℝ)) (h₁ : 1 ≤ h) (h₃ : h ≤ 3) :
    Slice (1/20) d v X Y (4/5) ∨ Slice (1/20) d v X' Y' (4/5) := by
  by_contra! hbad
  have hd' : 0 < d := by linarith only [hc,hd]
  have h₁' : 1 ≤ (h:ℝ) := by exact_mod_cast h₁
  have h₃' : (h:ℝ) ≤ 3 := by exact_mod_cast h₃
  have hXY : 0 < Y-X := pos_of_mul_pos_right (by linarith only [hw] : 0 < c*(Y-X)) hc.le
  have hXY' : 0 < Y'-X' := pos_of_mul_pos_right (by linarith only [hw'] : 0 < c*(Y'-X')) hc.le
  have hspan : 4/5 ≤ d*(Y-X) := by linarith only [hw,mul_le_mul_of_nonneg_right hd hXY.le]
  have hspan' : 4/5 ≤ d*(Y'-X') := by linarith only [hw',mul_le_mul_of_nonneg_right hd hXY'.le]
  obtain ⟨k,hk₀,hk₁⟩ := pinned _ _ _ _ _ _ hd' hspan (by norm_num) hbad.1
  obtain ⟨l,hl₀,hl₁⟩ := pinned _ _ _ _ _ _ hd' hspan' (by norm_num) hbad.2
  have hdmax : d ≤ 17/9*c := by
    apply (mul_le_mul_iff_left₀ hXY).mp
    linarith only [hk₀,hk₁,hw]
  have hu : 0 ≤ X'-Y := nonneg_of_mul_nonneg_right
    (by linarith only [hw,hx,h₁'] : 0 ≤ c*(X'-Y)) hc
  have hl : 0 ≤ Y'-X := nonneg_of_mul_nonneg_right
    (by linarith only [hw',hx,h₁'] : 0 ≤ c*(Y'-X)) hc
  have hlow : 2*(h:ℝ)-1 < (l:ℝ)-k := by
    linarith only [hk₁,hl₀,hw',hx,h₃',mul_le_mul_of_nonneg_right hd hl]
  have hhigh : (l:ℝ)-k < 2*(h:ℝ) := by
    linarith only [hk₀,hl₁,hw,hx,h₁',mul_le_mul_of_nonneg_right hdmax hu]
  have hlI : 2*h-1 < l-k := by exact_mod_cast hlow
  have huI : l-k < 2*h := by exact_mod_cast hhigh
  omega

theorem first_pair (c d u v : ℝ) (hc : 0 < c) (hd : 9/5*c ≤ d) :
    ∃ X Y : ℝ, d*(Y-X) = 4/5 ∧ Band (1/20) c u X Y ∧ Band (1/20) d v X Y := by
  obtain ⟨X,Y,hx,hw,hb⟩ := initial_band c u (1/20) hc 0
  obtain ⟨X',Y',hx',hw',hb'⟩ := initial_band c u (1/20) hc 1
  have hs := gap_collision (v:=v) (h:=1) (X:=X) (Y:=Y) (X':=X') (Y':=Y') hc hd
    (by linarith only [hw]) (by linarith only [hw'])
    (by push_cast at hx hx' ⊢; linarith only [hx,hx']) (by decide) (by decide)
  rcases hs with ⟨A,B,hA,hB,hAB,hb₂⟩|⟨A,B,hA,hB,hAB,hb₂⟩
  · exact ⟨A,B,hAB,band_inside hb hA hB,hb₂⟩
  · exact ⟨A,B,hAB,band_inside hb' hA hB,hb₂⟩

#check gap_collision
#print axioms gap_collision
#check first_pair
#print axioms first_pair

end GB18.Ratio
