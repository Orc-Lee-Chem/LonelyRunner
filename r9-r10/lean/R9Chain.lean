import R9Two

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Start inside any period, with phase length 35/49. -/
theorem first_band (c u : ℝ) (hc : 0 < c) (n : ℤ) :
    ∃ X Y : ℝ, c*X + u = n + 5/49 ∧ c*(Y-X) = 35/49 ∧ Band (5/49) c u X Y := by
  let X := ((n : ℝ)+5/49-u)/c
  let Y := ((n : ℝ)+40/49-u)/c
  have hx : c*X = (n : ℝ)+5/49-u := by unfold X; field_simp
  have hy : c*Y = (n : ℝ)+40/49-u := by unfold Y; field_simp
  refine ⟨X,Y,by linarith only [hx],by linarith only [hx,hy],
    gap_band _ _ _ _ _ n hc ?_ ?_⟩ <;> linarith

/-- Finite shifted lacunary interval theorem. The bound is independent of m.
The index m is the last index, hence the number of frequencies is m+1. -/
theorem doubling_band (c u : ℕ → ℝ) (X₀ Y₀ : ℝ) (m : ℕ)
    (hwidth : c 0 * (Y₀-X₀) = 35/49)
    (hfirst : Band (5/49) (c 0) (u 0) X₀ Y₀)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 2*c i ≤ c (i+1)) :
    ∃ X Y : ℝ, X₀ ≤ X ∧ Y ≤ Y₀ ∧ 30/49 ≤ c m*(Y-X) ∧
      ∀ i ≤ m, Band (5/49) (c i) (u i) X Y := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨X₀,Y₀,le_rfl,le_rfl,by linarith,?_⟩
    intro i hi
    have : i = 0 := by omega
    rw [this]
    exact hfirst
  | one =>
    have hpos : 0 ≤ Y₀-X₀ := nonneg_of_mul_nonneg_right
      (by linarith : 0 ≤ c 0*(Y₀-X₀)) (hc 0 (by omega))
    have hwd : 2*(35/49) ≤ c 1*(Y₀-X₀) := by
      linarith only [hwidth,mul_le_mul_of_nonneg_right (hd 0 (by omega)) hpos]
    obtain ⟨A,B,hA,hB,hAB,hb'⟩ := half_slice (5/49) (c 1) (u 1) X₀ Y₀ (35/49)
      (hc 1 le_rfl) hwd (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,hA,hB,by linarith only [hAB],?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact band_inside hfirst hA hB
    · exact hb'
  | more m ih _ =>
    obtain ⟨X,Y,hX,hY,he,hb⟩ := ih (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega))
    have hpos : 0 ≤ Y-X := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c m*(Y-X))
      (hc m (by omega))
    have hwd : 60/49 ≤ c (m+1)*(Y-X) := by
      linarith only [he,mul_le_mul_of_nonneg_right (hd m (by omega)) hpos]
    obtain ⟨A,B,hA,hB,hAB,hb₁,hb₂⟩ := two_slice (c (m+1)) (c (m+2))
      (u (m+1)) (u (m+2)) X Y (5/49) (35/49) rfl rfl
      (hc (m+1) (by omega)) (hd (m+1) (by omega)) hwd
    refine ⟨A,B,hX.trans hA,hB.trans hY,hAB.ge,?_⟩
    intro i hi
    rcases (show i ≤ m ∨ i = m+1 ∨ i = m+2 by omega) with hi|rfl|rfl
    · exact band_inside (hb i hi) hA hB
    · exact hb₁
    · exact hb₂

#print axioms first_band
#print axioms doubling_band
end R9Corank
