import TenMix

/-! The exceptional odd ratio 1:3 has negative correlation. This gives
the simpler uniform upper bound one fifth for every unequal pair. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {L g a b : ℕ} {ε : ℝ}

theorem sign_central {x : ℝ} (hl : -1/4≤x) (hu : x<1/4) : sign x=1 := by
  refine ite_eq_left ?_
  exact ⟨0,by simpa using hl,by simpa using hu⟩

theorem sign_outer {x : ℝ} (hl : 1/4≤x) (hu : x<3/4) : sign x= -1 := by
  have h := sign_half (x-1/2)
  rw [sub_add_cancel,sign_central (x:=x-1/2) (by linarith) (by linarith)] at h
  exact h

theorem three_identity (x : ℝ) : signedCount 1 3 x= -sign (3*x) := by
  let F (y : ℝ) := sign y + sign (y+1/3) + sign (y+2/3)
  have hF (y : ℝ) : F (y+1/3)=F y := by
    unfold F
    rw [show y+1/3+1/3=y+2/3 by ring,show y+1/3+2/3=y+((1:ℤ):ℝ) by push_cast; ring,sign_int]
    ring
  have hper (y : ℝ) (k : ℤ) : F (y+k)=F y := by
    unfold F
    rw [add_right_comm y (k:ℝ) (1/3),add_right_comm y (k:ℝ) (2/3),
      sign_int,sign_int,sign_int]
  have hh : signedCount 1 3 x=F x := by
    norm_num [signedCount,F,sum_range_succ]
  let n := ⌊3*x+1/4⌋
  let m := n/3
  let y := x-(n:ℝ)/3
  have hn₁ : (n:ℝ)≤3*x+1/4 := Int.floor_le _
  have hn₂ : 3*x+1/4 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have hl : -1/12≤y := by unfold y; linarith only [hn₁]
  have hu : y<1/4 := by unfold y; linarith only [hn₂]
  have he : F x=F y := by
    have hq : n=3*m ∨ n=3*m+1 ∨ n=3*m+2 := by unfold m; omega
    rcases hq with h|h|h
    · have h₀ : (n:ℝ)=3*m := by exact_mod_cast h
      rw [show x=y+m by unfold y; linarith only [h₀],hper]
    · have h₀ : (n:ℝ)=3*m+1 := by exact_mod_cast h
      rw [show x=y+1/3+m by unfold y; linarith only [h₀],hper,hF]
    · have h₀ : (n:ℝ)=3*m+2 := by exact_mod_cast h
      rw [show x=y+1/3+1/3+m by unfold y; linarith only [h₀],hper,hF,hF]
  rw [hh,he,show 3*x=3*y+n by unfold y; ring,sign_int]
  unfold F
  rw [sign_central (x:=y) (by linarith) hu,sign_outer (x:=y+1/3) (by linarith) (by linarith)]
  rcases lt_or_ge y (1/12) with h|h
  · rw [sign_outer (x:=y+2/3) (by linarith) (by linarith),
      sign_central (x:=3*y) (by linarith) (by linarith)]
    norm_num
  · rw [show y+2/3=y-1/3+((1:ℤ):ℝ) by push_cast; ring,sign_int,
      sign_central (x:=y-1/3) (by linarith) (by linarith),
      sign_outer (x:=3*y) (by linarith) (by linarith)]
    norm_num

theorem negative_third (hL : 0<L) (hg : 0<g) (h₁ : g ∣ L) (h₂ : g*3 ∣ L)
    (he : ∃ k : ℤ, 2*ε=k) (x : ℝ) :
    orbitSum L (fun y => tone g ε y*tone (g*3) ε y) x ≤ 0 := by
  obtain ⟨k,hk⟩ := he
  have hm := mix_formula hL (by decide : 0<1) (by decide : 0<3)
    (show g*1 ∣ L by simpa using h₁) h₂ hg ε x
  rw [mul_one] at hm
  have hu : (1:ℤ)*3*orbitSum L (fun y => tone g ε y*tone (g*3) ε y) x ≤ (L:ℤ)*0 := by
    push_cast at hm
    rw [one_mul,hm]
    apply orbit_upper
    intro y
    simp only [three_identity]
    have hh : 3*((g:ℝ)*y+ε)=(g:ℝ)*3*y+ε+k := by linarith only [hk]
    rw [hh,sign_int]
    have hsingle (t : ℝ) : signedCount 3 1 t=sign t := by simp [signedCount]
    rw [hsingle,neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  omega

theorem mixed_fifth (hL : 0<L) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (h₁ : g*a ∣ L) (h₂ : g*b ∣ L) (hg : 0<g) (hc : a.Coprime b)
    (he : ∃ k : ℤ, 2*ε=k) (x : ℝ) :
    5*orbitSum L (fun y => tone (g*a) ε y*tone (g*b) ε y) x ≤ (L:ℤ) := by
  by_cases h : a=1 ∧ b=3
  · obtain ⟨rfl,rfl⟩ := h
    rw [mul_one] at h₁ ⊢
    have := negative_third hL hg h₁ h₂ he x
    omega
  by_cases h' : a=3 ∧ b=1
  · obtain ⟨rfl,rfl⟩ := h'
    rw [mul_one] at h₂ ⊢
    simp_rw [mul_comm (tone (g*3) ε _) (tone g ε _)]
    have := negative_third hL hg h₂ h₁ he x
    omega
  have hm := pair_mixed hL ha hb h₁ h₂ hg hc ε x
  let S := orbitSum L (fun y => tone (g*a) ε y*tone (g*b) ε y) x
  change (a:ℤ)*b*S ≤ _ at hm
  change 5*S ≤ (L:ℤ)
  by_cases hs : S≤0
  · omega
  have hr : (0:ℤ)<(a:ℤ)*b*S := by
    have hpos : 0<S := by omega
    positivity
  have ho : a%2=1 ∧ b%2=1 := by
    by_contra! h₀
    by_cases ha₀ : a%2=0
    · simp [ha₀] at hm
      omega
    have hb₀ : b%2=0 := by omega
    simp [hb₀] at hm
    omega
  simp only [ho.1,ho.2,Nat.cast_one,mul_one] at hm
  have h₅ : (5:ℤ) ≤ (a:ℤ)*b := by
    have hh : 5≤a*b := by
      have h₃ := Nat.le_mul_of_pos_right a hb
      have h₄ := Nat.le_mul_of_pos_left b ha
      omega
    exact_mod_cast hh
  exact (mul_le_mul_of_nonneg_right h₅ (show 0≤S by omega)).trans hm

theorem pair_fifth (hL : 0<L) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (h₁ : a ∣ L) (h₂ : b ∣ L) (he : ∃ k : ℤ, 2*ε=k) (x : ℝ) :
    5*orbitSum L (fun y => tone a ε y*tone b ε y) x ≤ (L:ℤ) := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hq : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hr : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have h₃ : 0<a/g := Nat.pos_of_mul_pos_left (show 0<g*(a/g) by omega)
  have h₄ : 0<b/g := Nat.pos_of_mul_pos_left (show 0<g*(b/g) by omega)
  have hd : a/g≠b/g := by intro h; rw [h] at hq; omega
  have hh := mixed_fifth hL h₃ h₄ hd (by rwa [hq]) (by rwa [hr]) hg
    (Nat.coprime_div_gcd_div_gcd hg) he x
  rwa [hq,hr] at hh

#check sign_central
#print axioms sign_central
#check sign_outer
#print axioms sign_outer
#check three_identity
#print axioms three_identity
#check negative_third
#print axioms negative_third
#check mixed_fifth
#print axioms mixed_fifth
#check pair_fifth
#print axioms pair_fifth

end GB18.Ten
