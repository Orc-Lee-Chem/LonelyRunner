import ShortAxis

/-! Short pair relations become exact on the chosen lifted axis,
so the largest coordinate yields slopes of absolute value at most one. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


theorem cancel_integer {u : ℕ} (hu : u.Coprime p) {x : ℤ}
    (hd : (p:ℤ) ∣ u*x) : (p:ℤ) ∣ x := by
  obtain ⟨l,hl⟩ := hd
  have h := Nat.gcd_eq_gcd_ab u p
  rw [hu.gcd_eq_one,Int.natCast_one] at h
  refine ⟨l*Nat.gcdA u p+x*Nat.gcdB u p,?_⟩
  linear_combination x*h+Nat.gcdA u p*hl

variable {u v : ℕ} {x y g α β : ℤ}

theorem axis_pair_exact (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hx : shortLift g p u x) (hy : shortLift g p v y)
    (ha : |α| ≤ 49) (hb : |β| ≤ 49)
    (he : (p:ℤ) ∣ α*u+β*v) : α*x+β*y=0 := by
  obtain ⟨_,_,h₁,r,s,_,hs,hr',hs',hsx⟩ := hx
  obtain ⟨_,_,h₂,t,l,_,hl,ht',hl',hly⟩ := hy
  let C := α*r*l+β*t*s
  have hid : s*l*(α*x+β*y)=C*scale29 := by
    unfold C
    linear_combination α*l*hsx+β*s*hly
  have hdiv : (p:ℤ) ∣ (C*scale29)*g := by
    rw [← hid,mul_assoc]
    apply dvd_mul_of_dvd_right
    convert dvd_sub he (dvd_add (dvd_mul_of_dvd_right h₁ α) (dvd_mul_of_dvd_right h₂ β)) using 1
    ring
  have hg : (p:ℤ) ∣ C*g := by
    apply cancel_integer (scale_unit hp hp')
    convert hdiv using 1
    ring
  have hc : (p:ℤ) ∣ C*u := by
    convert dvd_add (dvd_mul_of_dvd_right h₁ C) (dvd_mul_of_dvd_right hg x) using 1
    ring
  have hbound : |C| < (p:ℤ) := by
    have h₃ {i j k : ℤ} (hi : |i| ≤ 49) (hj : |j| ≤ 29) (hk : |k| ≤ 29) :
        |i*j*k| ≤ 49*29*29 := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (by norm_num)) hk
        (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans_lt ((add_le_add (h₃ ha hr' hl') (h₃ hb ht' hs')).trans_lt
      (by omega))
  have hzero := unit_coeff (M:=p) le_rfl hu hbound hc
  rw [hzero,zero_mul] at hid
  exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero hs hl)

theorem axis_pair_order (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hx : shortLift g p u x) (hy : shortLift g p v y) (hle : |y| ≤ |x|)
    (ha : |α| ≤ 49) (hb : |β| ≤ 49)
    (he : (p:ℤ) ∣ α*u+β*v) : |α| ≤ |β| := by
  have hg := axis_pair_exact hp hp' hu hx hy ha hb he
  have hh := congrArg abs (show α*x= -(β*y) by linarith only [hg])
  rw [abs_mul,abs_neg,abs_mul] at hh
  exact le_of_mul_le_mul_right
    (hh.le.trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _))) (abs_pos.mpr hx.1)

end GB18.Multi
