import ScaledForm
import ScaledProbe

/-! Outside a signed unit resonance the large-denominator estimate
has constant 12/25 on the scale p/N². -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1500000
variable {p u v z N : ℕ} {A B : ℤ}

theorem scaled_cross_nonzero (hN : 20 ≤ N)
    (huz : free2 p (20*N) u z) (hvz : free2 p (20*N) v z)
    (hs : |A|+|B| ≤ 8) (he : (p:ℤ) ∣ A*(u:ℤ)+B*(v:ℤ)-z) :
    0 < |A| ∧ 0 < |B| := by
  have aux {x : ℕ} (h : free2 p (20*N) x z) : free2 p 400 x z :=
    fun a b ha hb => h a b (by omega) (by omega)
  exact cross_nonzero (aux huz) (aux hvz) hs he

theorem scaled_band (hN : 20 ≤ N) (huz : free2 p (20*N) u z) (hs : |A|+|B| = 3)
    (hb : 0 < |B|) (he : (p:ℤ) ∣ A*(u:ℤ)+B*(v:ℤ)-z) :
    free2 p (6*N) u v := by
  intro x y hx hy hd
  have h₁ : |B*x-A*y| < ((20*N:ℕ):ℤ) := by
    have h₂ := mul_le_mul_of_nonneg_left hx.le (abs_nonneg B)
    have h₃ := mul_le_mul_of_nonneg_left hy.le (abs_nonneg A)
    have h₄ := abs_sub (B*x) (A*y)
    rw [abs_mul,abs_mul] at h₄
    have h₅ := congrArg (fun t => t*((6*N:ℕ):ℤ)) hs
    have h₆ : 18*(N:ℤ) < 20*N := by omega
    push_cast at h₂ h₃ h₅ ⊢
    linarith only [h₂,h₃,h₄,h₅,h₆]
  have hh : (p:ℤ) ∣ (B*x-A*y)*(u:ℤ)+y*z := by
    convert dvd_sub (dvd_mul_of_dvd_right hd B) (dvd_mul_of_dvd_right he y) using 1
    ring
  obtain ⟨h,rfl⟩ := huz (B*x-A*y) y h₁ (by omega) hh
  simp only [mul_zero,sub_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_left (abs_pos.mp hb),rfl⟩

theorem large_or_unit (hN : 20 ≤ N) (hp : 0 < p)
    (huz : free2 p (20*N) u z) (hvz : free2 p (20*N) v z)
    (huv : free2 p (4*N) u v) (s : ℝ) :
    12*p ≤ 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s z).card ∨
      ∃ a b : ℤ, |a|=1 ∧ |b|=1 ∧ (p:ℤ) ∣ a*(u:ℤ)+b*(v:ℤ)-z := by
  by_cases hc : 12*p ≤ 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s z).card
  · exact Or.inl hc
  right
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ)<N := by linarith
  let t := 20/(N:ℝ)
  have ht : 0<t := by unfold t; positivity
  have ht' : t≤1 := (div_le_one hn').mpr hn
  have ht₀ : t/10 = 2/(N:ℝ) := by unfold t;ring
  have hs : narrow ((u:ℝ)/p) ((v:ℝ)/p) ((z:ℝ)/p) (t*(3/80)) (t/10) := by
    rw [ht₀]
    apply narrow_of_count (K:=5) hp (by decide) (by omega) huv _ _ (lt_of_not_ge hc)
    · unfold t
      push_cast
      apply le_of_eq
      ring
    · push_cast
      apply le_of_eq
      ring
  have hg : gridApprox ((u:ℝ)/p) ((v:ℝ)/p) (t/80) := by
    rw [show t/80 = 1/((4*N:ℕ):ℝ) by unfold t;push_cast;ring]
    exact gridApprox_of_pair hp (by omega) huv
  have hg' : gridApprox ((u:ℝ)/p) ((z:ℝ)/p) (t/400) := by
    rw [show t/400 = 1/((20*N:ℕ):ℝ) by unfold t;push_cast;ring]
    exact gridApprox_of_pair hp (by omega) huz
  obtain ⟨a,b,k,h₀,he⟩ := short_form_scaled ht ht' hg hs
  have hd := short_form_mod hp he
  obtain ⟨ha,hb⟩ := scaled_cross_nonzero hN huz hvz h₀ hd
  have h₁ : |a|+|b| ≤ 3 := by
    by_contra! hn
    exact probe_ge_four ht ht' hg' hs he hb (by omega) h₀
  by_cases h₂ : |a|+|b| = 3
  · have hw : narrow ((u:ℝ)/p) ((v:ℝ)/p) ((z:ℝ)/p) (t*(1/24)) (t/10) := by
      rw [ht₀]
      apply narrow_of_count (K:=7) hp (by decide) (by omega)
        (scaled_band hN huz h₂ hb hd) _ _ (lt_of_not_ge hc)
      · unfold t
        push_cast
        apply le_of_eq
        ring
      · push_cast
        linarith only [sq_nonneg (N:ℝ)]
    exact False.elim (probe_three ht ht' hg' hw he hb h₂)
  exact ⟨a,b,by omega,by omega,hd⟩

end GB18.GeneralArc
