import R9Slotted

/- Recognize the slots by a pair of short modular multiples. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem cancel21 (x : ℕ) (z : ℤ) (h : x.Coprime 21)
    (hd : (21 : ℤ) ∣ (x : ℤ)*z) : (21 : ℤ) ∣ z := by
  obtain ⟨k,hk⟩ := gridResidue_solution x 21 h (by decide) 1
  norm_num only [Nat.cast_ofNat] at hk
  obtain ⟨t,ht⟩ := hd
  refine ⟨(gridResidue x 21 1 : ℤ)*t-k*z,?_⟩
  linear_combination (gridResidue x 21 1 : ℤ)*ht-z*hk

theorem multiple_slot (p a c d : ℕ)
    (hp : p.Prime) (hlarge : 21 < p)
    (hd : d.Coprime 21) (hbound : 200*d ≤ p)
    (hm : (p : ℤ) ∣ (d : ℤ)*c-21*a) :
    ∃ r i x : ℕ, (p : ℤ) ∣ (a : ℤ)-r*c ∧ nearSlot p r i ∧
      0 < x ∧ x < 21 ∧ i*x%21 = 1 ∧ (21 : ℤ) ∣ (d : ℤ)*x+p := by
  have hcop : p.Coprime 21 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hlarge)
  let i := gridResidue p 21 (-(d : ℤ))
  let x := gridResidue d 21 (-(p : ℤ))
  obtain ⟨q,hq⟩ := gridResidue_solution p 21 hcop (by decide) (-(d : ℤ))
  obtain ⟨k,hk⟩ := gridResidue_solution d 21 hd (by decide) (-(p : ℤ))
  norm_num only [Nat.cast_ofNat] at hq hk
  change (p : ℤ)*i-21*q = -(d : ℤ) at hq
  change (d : ℤ)*x-21*k = -(p : ℤ) at hk
  let r := q.toNat
  have hq₀ : 0 ≤ q := by
    have hh := Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg i)
    omega
  have hr : (r : ℤ) = q := Int.toNat_of_nonneg hq₀
  have hx₀ : (21 : ℤ) ∣ (i : ℤ)*x-1 := by
    apply cancel21 p _ hcop
    refine ⟨q*x-k,?_⟩
    linear_combination (x : ℤ)*hq-hk
  have hx : i*x%21 = 1 := by
    obtain ⟨l,hl⟩ := hx₀
    have he : ((i*x : ℕ) : ℤ) = 21*l+1 := by rw [Nat.cast_mul]; omega
    omega
  refine ⟨r,i,x,?_,?_,?_,gridResidue_lt d 21 (by decide) _,hx,⟨k,by omega⟩⟩
  · obtain ⟨t,ht⟩ := hm
    obtain ⟨u,hu⟩ := gridResidue_solution 21 p hcop.symm hp.pos 1
    norm_num only [Nat.cast_ofNat] at hu
    let g := (gridResidue 21 p 1 : ℤ)
    have hstep : 21*((a : ℤ)-r*c) = (p : ℤ)*(-t-(i : ℤ)*c) := by
      rw [hr]
      linear_combination (c : ℤ)*hq-ht
    refine ⟨g*(-t-(i : ℤ)*c)-u*((a : ℤ)-r*c),?_⟩
    unfold g
    linear_combination (gridResidue 21 p 1 : ℤ)*hstep - ((a : ℤ)-r*c)*hu
  · unfold nearSlot
    rw [hr,show 21*q-(p : ℤ)*i = d by omega,abs_of_nonneg (Int.natCast_nonneg d)]
    exact_mod_cast hbound
  · by_contra! h
    simp [show x = 0 by omega] at hx

#print axioms cancel21
#print axioms multiple_slot
end R9Corank
