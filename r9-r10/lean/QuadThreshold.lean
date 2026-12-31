import BalancedQuad

/-! A single explicit integer threshold for all cuts, independent of direction. -/
namespace GB18.Blend
set_option maxHeartbeats 850000

def crest (N m : ℕ) := (41*m+79-20*N)/80

def admissible (N m y : ℕ) : Prop :=
  let t := crest N m
  41*m*N*t+40*N*t < 20*N^2*t+40*N*t^2+82*y

theorem quad_bracket {N a b : ℕ} (hN : 20 ≤ N) (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ 20*N*k*k ≤ 41*a*b+20*N*k ∧ 41*a*b ≤ 20*N*k*(k+1) := by
  have hex : ∃ k : ℕ, 41*a*b ≤ 20*N*k*(k+1) := by
    refine ⟨41*a*b,?_⟩
    exact (Nat.le_mul_of_pos_left _ (show 0<20*N by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  let k := Nat.find hex
  have hu : 41*a*b ≤ 20*N*k*(k+1) := Nat.find_spec hex
  have hk : 0<k := by
    by_contra! h
    have := show 0<41*a*b by positivity
    rw [show k=0 by omega] at hu
    simp at hu
    omega
  have hl := Nat.find_min hex (m:=k-1) (show k-1<k by omega)
  rw [Nat.sub_add_cancel hk,Nat.mul_sub,Nat.sub_mul,Nat.mul_one] at hl
  refine ⟨k,hk,?_,hu⟩
  omega

theorem threshold_all {N m y : ℕ} (h : admissible N m y) (k : ℕ) :
    41*m*N*k+40*N*k < 20*N^2*k+40*N*k^2+82*y := by
  let t := crest N m
  change 41*m*N*t+40*N*t < 20*N^2*t+40*N*t^2+82*y at h
  have hlo : 41*m ≤ 20*N+80*t := by unfold t crest; omega
  have hh : t=0 ∨ 20*N+80*t ≤ 41*m+80 := by unfold t crest; omega
  rcases lt_trichotomy t k with hlt | he | hgt
  · have h₁ : 41*m+40 ≤ 20*N+40*(t+k) := by omega
    have hw := Nat.mul_le_mul_right N h₁
    have hg := Nat.mul_le_mul_right (k-t) hw
    zify [hlt.le] at hg
    zify at h ⊢
    linarith only [h,hg]
  · rwa [← he]
  · have h₁ : 20*N+40*(t+k) ≤ 41*m+40 := by omega
    have hw := Nat.mul_le_mul_right N h₁
    have hg := Nat.mul_le_mul_right (t-k) hw
    zify [hgt.le] at hg
    zify at h ⊢
    linarith only [h,hg]

theorem threshold_test {N a b : ℕ} (hN : 20 ≤ N)
    (ha : 0<a) (hb : 0<b) (h : admissible N (a+b) (a*b)) :
    let r : ℝ := b*(41/(20*N:ℝ))
    ∃ f c, linearTest a 2 r c 1 f ∧ (a:ℝ)/(20*N)+c*a*(40/(20*N:ℝ))+r-1 < 0 := by
  obtain ⟨k,hk,hl,hu⟩ := quad_bracket hN ha hb
  have hc : 41*(a+b)*N*k+40*N*k < 20*N^2*k+40*N*k^2+82*a*b := by
    simpa only [mul_assoc] using threshold_all h k
  obtain ⟨⟨f,hf⟩,ht⟩ := quad_integer hN ha hb hk hl hu hc
  exact ⟨f,_,hf,ht⟩

end GB18.Blend

