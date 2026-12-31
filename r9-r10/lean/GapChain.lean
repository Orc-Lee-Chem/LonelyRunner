import GapTriple

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- After the first one, two or three positions each block adds two.
There is no prescribed initial period. -/
theorem free_chain {q : ℝ} (hq : 9/5 ≤ q) (W : ℕ → ℝ)
    (c u : ℕ → ℝ) (m : ℕ)
    (hw₀ : W 0 = 4/5) (hW : ∀ i, 0 < W i)
    (hs : ∀ i, i < (m-1)/2 → Step q (1/20) (W i) (W (i+1)))
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, q*c i ≤ c (i+1)) :
    ∃ X Y : ℝ, W ((m-1)/2) ≤ c m*(Y-X) ∧
      ∀ i ≤ m, Band (1/20) (c i) (u i) X Y := by
  induction m using Nat.twoStepInduction with
  | zero =>
    obtain ⟨X,Y,_,hw,hb⟩ := initial_band (c 0) (u 0) (1/20) (hc 0 le_rfl) 0
    refine ⟨X,Y,?_,?_⟩
    · change W 0 ≤ _
      linarith only [hw₀,hw]
    intro i hi
    have : i = 0 := by omega
    rw [this]
    exact hb
  | one =>
    have h₀ := hc 0 (by decide)
    obtain ⟨X,Y,hw,hb,hb'⟩ := first_pair _ _ (u 0) (u 1) h₀
      ((mul_le_mul_of_nonneg_right hq h₀.le).trans (hd 0 (by decide)))
    refine ⟨X,Y,(hw₀.trans hw.symm).le,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hb
    · exact hb'
  | more m ih _ =>
    by_cases hm : m = 0
    · subst m
      have h₀ := hc 0 (by decide)
      have h₁ := hc 1 (by decide)
      obtain ⟨X,Y,hw,hb,hb',hb''⟩ := first_triple (c 0) (c 1) (c 2) (u 0) (u 1) (u 2) h₀
        ((mul_le_mul_of_nonneg_right hq h₀.le).trans (hd 0 (by decide)))
        ((mul_le_mul_of_nonneg_right hq h₁.le).trans (hd 1 (by decide)))
      refine ⟨X,Y,(hw₀.trans hw.symm).le,?_⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact hb
      · exact hb'
      · exact hb''
    obtain ⟨X,Y,he,hb⟩ := ih (fun i hi => hs i (by omega))
      (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega))
    have hpos : 0 ≤ Y-X := nonneg_of_mul_nonneg_right
      ((hW _).le.trans he) (hc m (by omega))
    have s := hs ((m-1)/2) (by omega)
    have hwd : q*W ((m-1)/2) ≤ c (m+1)*(Y-X) := by
      refine (mul_le_mul_of_nonneg_left he s.hq.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd m (by omega)) hpos
    obtain ⟨A,B,hA,hB,hAB,hb₁,hb₂⟩ := variable_step s (c (m+1)) (c (m+2))
      (u (m+1)) (u (m+2)) X Y (hc (m+1) (by omega)) (hd (m+1) (by omega)) hwd
    rw [show (m+2-1)/2 = (m-1)/2+1 by omega]
    refine ⟨A,B,hAB.ge,?_⟩
    intro i hi
    rcases (show i ≤ m ∨ i = m+1 ∨ i = m+2 by omega) with hi|rfl|rfl
    · exact band_inside (hb i hi) hA hB
    · exact hb₁
    · exact hb₂

theorem eleven_band (c u : ℕ → ℝ) (m : ℕ) (hm : m ≤ 10)
    (hc : ∀ i ≤ m, 0 < c i) (hd : ∀ i < m, 9087/5000*c i ≤ c (i+1)) :
    ∃ X Y : ℝ, 50006/100000 ≤ c m*(Y-X) ∧
      ∀ i ≤ m, Band (1/20) (c i) (u i) X Y := by
  let W (i : ℕ) : ℝ := if i = 0 then 4/5 else if i = 1 then 76783/100000 else
    if i = 2 then 718049/1000000 else if i = 3 then 635837/1000000 else 50006/100000
  have hmin (i : ℕ) : 50006/100000 ≤ W i := by
    unfold W
    split_ifs <;> norm_num
  have hW (i : ℕ) : 0 < W i := lt_of_lt_of_le (by norm_num) (hmin i)
  have hs (i : ℕ) (hi : i < (m-1)/2) :
      Step (9087/5000) (1/20) (W i) (W (i+1)) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    all_goals constructor <;> norm_num [W]
  obtain ⟨X,Y,he,hb⟩ := free_chain (by norm_num : (9/5:ℝ) ≤ 9087/5000)
    W c u m (by simp [W]) hW hs hc hd
  exact ⟨X,Y,(hmin _).trans he,hb⟩

#check free_chain
#print axioms free_chain
#check eleven_band
#print axioms eleven_band

end GB18.Ratio
