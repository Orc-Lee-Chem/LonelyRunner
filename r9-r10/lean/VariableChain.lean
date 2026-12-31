import VariableStep

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- Positions indexed from zero. An odd number of transitions uses
one single step at the start and pairs for the rest. -/
theorem variable_chain {q r : ℝ} (W : ℕ → ℝ) (c u : ℕ → ℝ) (X₀ Y₀ : ℝ) (m : ℕ)
    (hw₀ : W 0 = 1-2*r) (hW : ∀ i, 0 < W i)
    (hs : ∀ i, i < (m+1)/2 → Step q r (W i) (W (i+1)))
    (hwidth : c 0*(Y₀-X₀) = W 0)
    (hfirst : Band r (c 0) (u 0) X₀ Y₀)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, q*c i ≤ c (i+1)) :
    ∃ X Y : ℝ, X₀ ≤ X ∧ Y ≤ Y₀ ∧ W ((m+1)/2) ≤ c m*(Y-X) ∧
      ∀ i ≤ m, Band r (c i) (u i) X Y := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨X₀,Y₀,le_rfl,le_rfl,hwidth.ge,?_⟩
    intro i hi
    have : i = 0 := by omega
    rw [this]
    exact hfirst
  | one =>
    have hpos : 0 ≤ Y₀-X₀ := nonneg_of_mul_nonneg_right
      ((hW 0).le.trans hwidth.ge) (hc 0 (by omega))
    have s := hs 0 (by decide)
    have hwd : 2*(W 1+r) ≤ c 1*(Y₀-X₀) := by
      have ht : 2*(W 1+r) ≤ q*(1-2*r) := s.htake
      rw [← hw₀,← hwidth,← mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (hd 0 (by decide)) hpos)
    obtain ⟨A,B,hA,hB,hAB,hb'⟩ := half_slice r (c 1) (u 1) X₀ Y₀ (W 1+r)
      (hc 1 le_rfl) hwd (by linarith only [s.hshort]) s.hr (add_nonneg (hW 1).le s.hr)
    rw [add_sub_cancel_right] at hAB
    refine ⟨A,B,hA,hB,hAB.ge,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact band_inside hfirst hA hB
    · exact hb'
  | more m ih _ =>
    obtain ⟨X,Y,hX,hY,he,hb⟩ := ih (fun i hi => hs i (by omega))
      (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega))
    have hpos : 0 ≤ Y-X := nonneg_of_mul_nonneg_right
      ((hW _).le.trans he) (hc m (by omega))
    have s := hs ((m+1)/2) (by omega)
    have hwd : q*W ((m+1)/2) ≤ c (m+1)*(Y-X) := by
      refine (mul_le_mul_of_nonneg_left he s.hq.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd m (by omega)) hpos
    obtain ⟨A,B,hA,hB,hAB,hb₁,hb₂⟩ := variable_step s (c (m+1)) (c (m+2))
      (u (m+1)) (u (m+2)) X Y (hc (m+1) (by omega)) (hd (m+1) (by omega)) hwd
    rw [show (m+2+1)/2 = (m+1)/2+1 by omega]
    refine ⟨A,B,hX.trans hA,hB.trans hY,hAB.ge,?_⟩
    intro i hi
    rcases (show i ≤ m ∨ i = m+1 ∨ i = m+2 by omega) with hi|rfl|rfl
    · exact band_inside (hb i hi) hA hB
    · exact hb₁
    · exact hb₂

theorem initial_band (c u r : ℝ) (hc : 0 < c) (n : ℤ) :
    ∃ X Y : ℝ, c*X + u = n + r ∧ c*(Y-X) = 1-2*r ∧ Band r c u X Y := by
  let X := ((n : ℝ)+r-u)/c
  let Y := ((n : ℝ)+1-r-u)/c
  have hx : c*X = (n : ℝ)+r-u := by unfold X; field_simp
  have hy : c*Y = (n : ℝ)+1-r-u := by unfold Y; field_simp
  refine ⟨X,Y,by linarith only [hx],by linarith only [hx,hy],
    gap_band _ _ _ _ _ n hc ?_ ?_⟩ <;> linarith only [hx,hy]

#check variable_chain
#print axioms variable_chain
#check initial_band
#print axioms initial_band

end GB18.Ratio
