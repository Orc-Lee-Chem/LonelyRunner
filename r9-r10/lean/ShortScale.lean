import PairThirty

/-! Clear all candidate ratios with one common scale and record each numerator
and denominator, as well as an integral representative on a shared axis. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


def scale29 : ℕ := 2329089562800

theorem scale_unit (hp : p.Prime) (h : 160000 ≤ p) : scale29.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rw [show scale29 = 75600*46189*667 by decide]
  intro hd
  rcases hp.dvd_mul.mp hd with hh|hh
  · rcases hp.dvd_mul.mp hh with he|he
    · have := Nat.le_of_dvd (by decide : 0 < 75600) he
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 46189) he
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 667) hh
    omega

theorem scale_clear (b : ℤ) (hb : b ≠ 0) (hl : |b| < 30) :
    ∃ y : ℤ, (scale29:ℤ) = b*y ∧ y ≠ 0 ∧ |y| ≤ scale29 := by
  have hg : ∀ x : Fin 30, x.val ≠ 0 → x.val ∣ scale29 := by decide
  rw [abs_lt] at hl
  have hd : |b| ∣ (scale29:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show b.natAbs ∣ scale29 from hg ⟨b.natAbs,by omega⟩ (by simp [hb]))
  rw [abs_dvd] at hd
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,hy,?_,?_⟩
  · intro he
    rw [he,mul_zero] at hy
    norm_num [scale29] at hy
  · have h : (scale29:ℤ) = |b| * |y| := by rw [← abs_mul,← hy,abs_of_nonneg (by omega)]
    have ht : 0 < |b| := abs_pos.mpr hb
    nlinarith [show (1:ℤ) ≤ |b| by omega,abs_nonneg y]

def shortLift (g : ℤ) (p v : ℕ) (x : ℤ) :=
  x ≠ 0 ∧ |x| ≤ 67543597321200 ∧ (p:ℤ) ∣ (v:ℤ)-x*g ∧
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ |a| ≤ 29 ∧ |b| ≤ 29 ∧ b*x=a*scale29

theorem lift_nonfree {u v : ℕ} {g : ℤ} (hprime : p.Prime) (hp : 160000 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p)
    (hg : (p:ℤ) ∣ (u:ℤ)-scale29*g) (hf : ¬ free2 p 30 u v) :
    ∃ x, shortLift g p v x := by
  unfold free2 at hf
  push Not at hf
  obtain ⟨a,b,ha,hb,h,hn⟩ := hf
  have ha' : a ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at h
    have := unit_coeff (M:=30) (by omega) hv hb h
    tauto
  have hb' : b ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at h
    exact ha' (unit_coeff (M:=30) (by omega) hu ha h)
  obtain ⟨y,hy,hn',hl⟩ := scale_clear b hb' (by omega)
  refine ⟨-a*y,mul_ne_zero (neg_ne_zero.mpr ha') hn',?_,?_, -a,b,
      neg_ne_zero.mpr ha',hb',by rw [abs_neg]; omega,by omega,?_⟩
  · rw [abs_mul,abs_neg]
    exact mul_le_mul (show |a| ≤ 29 by omega)
      (show |y| ≤ 2329089562800 by simpa [scale29] using hl) (abs_nonneg _) (by norm_num)
  · obtain ⟨q,hq⟩ := h
    obtain ⟨r,hr⟩ := hg
    have hdiv : (p:ℤ) ∣ (scale29:ℤ)*(v-(-a*y)*g) := by
      refine ⟨y*q-a*y*r,?_⟩
      linear_combination y*hq - a*y*hr + v*hy
    obtain ⟨l,hl'⟩ := hdiv
    have he := Nat.gcd_eq_gcd_ab scale29 p
    rw [(scale_unit hprime hp).gcd_eq_one,Int.natCast_one] at he
    refine ⟨l*Nat.gcdA scale29 p+(v-(-a*y)*g)*Nat.gcdB scale29 p,?_⟩
    linear_combination (v-(-a*y)*g)*he+Nat.gcdA scale29 p*hl'
  · rw [hy]
    ring

end GB18.Multi
