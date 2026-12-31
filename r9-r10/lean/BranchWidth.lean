import MixedRectangle
import ShortAxis

/-! A short relation with the new branch slope would give a forbidden
three-term relation with the isolated column. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1000000

variable {p a b : ℕ}

def branchWidth (a b : ℕ) := b*(399-a/2)

theorem branch_bounds (ha : a ≤ 49) (hb : 0 < b) :
    375 ≤ branchWidth a b := by
  unfold branchWidth
  exact (show 375 ≤ 399-a/2 by omega).trans (Nat.le_mul_of_pos_left _ hb)

theorem centered_ratio (hc : a.Coprime b) (hb : 0 < b) (q : ℤ) :
    ∃ x y : ℤ, q=b*x+a*y ∧ 2*|y| ≤ b := by
  let w := Nat.gcdA a b*q
  let t := (w+(b:ℤ)/2)/(b:ℤ)
  have he := Nat.gcd_eq_gcd_ab a b
  rw [hc.gcd_eq_one,Int.natCast_one] at he
  refine ⟨Nat.gcdB a b*q+a*t,w-b*t,?_,?_⟩
  · unfold w
    linear_combination q*he
  · have h₁ := Int.emod_nonneg (w+(b:ℤ)/2) (show (b:ℤ)≠0 by omega)
    have h₂ := Int.emod_lt_of_pos (w+(b:ℤ)/2) (show (0:ℤ)<b by omega)
    have h₃ : w+(b:ℤ)/2-b*t=(w+(b:ℤ)/2) % b := by
      unfold t
      rw [Int.emod_def]
    rcases le_total 0 (w-b*t) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega

theorem short_decomposition (hc : a.Coprime b) (ha : a ≤ 49) (hb : 0 < b)
    (hb' : b ≤ 49) (q : ℤ) (hq : |q| < branchWidth a b) :
    ∃ x y : ℤ, q=b*x+a*y ∧ |x| < 400 ∧ |y| < 400 := by
  obtain ⟨x,y,he,hy⟩ := centered_ratio hc hb q
  have hx : |x| < 400 := by
    have h₁ : (b:ℤ)*|x| ≤ |q| + a*|y| := by
      have hh := abs_sub q ((a:ℤ)*y)
      rw [show q-a*y=b*x by linarith,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg b),
        abs_of_nonneg (Int.natCast_nonneg a)] at hh
      exact hh
    have h₂ : 2*((399-a/2:ℕ):ℤ)+(a:ℤ) ≤ 799 := by omega
    unfold branchWidth at hq
    rw [Nat.cast_mul] at hq
    have hb₀ : (0:ℤ)<b := by omega
    apply lt_of_mul_lt_mul_left _ hb₀.le
    linarith only [h₁,hq,mul_le_mul_of_nonneg_left h₂ hb₀.le,
      mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg a),hb₀]
  exact ⟨x,y,he,hx,by omega⟩

variable {v : Fin 19 → ℕ} {o i z : Fin 19} {σ T : ℤ}

theorem branch_free (hp : p.Prime) (hp' : 160000 ≤ p) (hz : loneColumn p v z)
    (ho : o ∈ (units (N:=20) p v).erase z)
    (hi : i ∈ (units (N:=20) p v).erase z) (hne : o ≠ i)
    (hc : a.Coprime b) (ha : a ≤ 49) (hb : 0 < b) (hb' : b ≤ 49)
    (hσ : |σ| = 1) (hs : (p:ℤ) ∣ b*σ*v i-a*v o)
    (ht : (p:ℤ) ∣ (v o:ℤ)*T-b*v z) :
    freeRect p (branchWidth a b) 400 1 T := by
  intro q c hq hq' he
  by_cases h : c=0
  · subst c
    have hle : branchWidth a b ≤ 49*399 :=
      Nat.mul_le_mul hb' (Nat.sub_le ..)
    simp only [mul_one,zero_mul,add_zero] at he
    exact ⟨Int.eq_zero_of_abs_lt_dvd he (by omega),rfl⟩
  exfalso
  obtain ⟨x,y,hxy,hx,hy⟩ := short_decomposition hc ha hb hb' q hq
  have hy' : |y*σ| < 400 := by rwa [abs_mul,hσ,mul_one]
  have hsub : ({o,i} : Finset (Fin 19)) ⊆ (units (N:=20) p v).erase z :=
    insert_subset ho (singleton_subset_iff.mpr hi)
  apply hz.2 _ hsub (by simp [hne]) c h hq' (fun j => if j=o then x else y*σ)
  · intro j _
    split <;> omega
  · simp only [sum_insert (show o ∉ ({i} : Finset (Fin 19)) by simp [hne]), sum_singleton,
      ite_eq_right (Ne.symm hne)]
    have hcop : b.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd =>
      by have := Nat.le_of_dvd hb hd; omega)).symm
    obtain ⟨l,hl⟩ := he
    obtain ⟨m,hm⟩ := hs
    obtain ⟨n,hn⟩ := ht
    let Z := c*(v z:ℤ)+(x*v o+y*σ*v i)
    have he' : (b:ℤ)*Z=p*(v o*l+y*m-c*n) := by
      unfold Z
      linear_combination (v o:ℤ)*hl + y*hm - c*hn - (v o:ℤ)*hxy
    have hh := Nat.gcd_eq_gcd_ab b p
    rw [hcop.gcd_eq_one,Int.natCast_one] at hh
    change (p:ℤ) ∣ Z
    refine ⟨(v o*l+y*m-c*n)*Nat.gcdA b p+Z*Nat.gcdB b p,?_⟩
    linear_combination Z*hh+Nat.gcdA b p*he'

end GB18.Multi
