import R9Doubling

/-! A train of short arcs leaves enough room in an open common gap.
Uses only p ≥ 160000, 39 ≤ b and 2*b ≤ p. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


theorem extra_room {p b : ℕ} (hp : 160000≤p) (hb : 39≤b) (hbp : 2*b≤p)
    (x u : ℝ) :
    ∃ X Y : ℝ, 1 < (p:ℝ)*(Y-X) ∧ x≤X ∧ Y≤x+0.00258 ∧ Band (1/20) b u X Y := by
  have hp' : (160000:ℝ)≤p := by exact_mod_cast hp
  have hb' : (39:ℝ)≤b := by exact_mod_cast hb
  have hbp' : 2*(b:ℝ)≤p := by exact_mod_cast hbp
  have hp₀ : (0:ℝ)<p := by linarith
  have hb₀ : (0:ℝ)<b := by linarith
  let L : ℝ := 1.1/p
  have hL : (p:ℝ)*L=1.1 := by unfold L; field_simp
  have hL' : L≤0.000006875 := by
    unfold L
    rw [div_le_iff₀ hp₀]
    linarith
  have hshort : (b:ℝ)*L≤0.55 := by
    unfold L
    rw [← mul_div_assoc,div_le_iff₀ hp₀]
    linarith
  by_cases h : Band (1/20) b u x (x+L)
  · exact ⟨x,x+L,by rw [add_sub_cancel_left,hL]; norm_num,le_rfl,by linarith,h⟩
  unfold Band at h
  push Not at h
  obtain ⟨t,ht,ht',n,hn⟩ := h
  rw [abs_le] at hn
  let X := ((n:ℝ)+1/20-u)/b
  have he : (b:ℝ)*X+u=(n:ℝ)+1/20 := by
    unfold X
    field_simp
    ring
  have hx : t≤X := by
    apply (mul_le_mul_iff_right₀ hb₀).mp
    linarith
  have hy : X≤t+1/390 := by
    apply (mul_le_mul_iff_right₀ hb₀).mp
    linarith
  refine ⟨X,X+L,by rw [add_sub_cancel_left,hL]; norm_num,ht.le.trans hx,by linarith,?_⟩
  apply gap_band _ _ _ _ _ n hb₀ he.ge
  linarith

theorem lift_gap {p w b : ℕ} {v : Fin 19 → ℕ} {A : Finset ℤ}
    {D : ℤ} {s : ℝ} (hp : 160000≤p) (hw : w.Coprime p)
    (hb : 39≤b) (hbp : 2*b≤p)
    (hf : ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D)
    (hs : safePhase 20 p v s)
    (hgap : ∃ i∈A, ∀ j∈A, ∀ n : ℤ, 0.05129 ≤ |(j:ℝ)*s-i*s-n-0.05129|) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨i,_,hg⟩ := hgap
  obtain ⟨X,Y,hwide,hX,hY,hband⟩ := extra_room hp hb hbp (-0.05258-i*s) (D*s)
  have horbit : ∀ c∈remaining p v, ∃ a : ℕ, ∃ d : ℤ,
      Fold p w c a d ∧ Band (1/20) a (d*s) X Y := by
    intro c hc
    rcases hf c hc with ⟨j,hj,hc'⟩|hc'
    · refine ⟨1,j,hc',?_⟩
      intro t ht ht' n
      push_cast
      rcases le_abs.mp (hg j hj n) with h|h
      · apply lt_of_lt_of_le _ (le_abs_self _)
        linarith only [ht,h,hX]
      · apply lt_of_lt_of_le _ (neg_le_abs _)
        linarith only [ht',h,hY]
    exact ⟨b,D,hc',hband⟩
  have h₁ : (1:ℝ)/(↑(20:ℕ):ℝ) = 1/20 := by norm_num
  simp only [← h₁] at horbit ⊢
  exact wide_unit 20 p w v s X Y (by omega) hw hs hwide horbit

#check extra_room
#print axioms extra_room
#check lift_gap
#print axioms lift_gap

end GB18.Ten
