import PrimeBlockTools

/- Two translated length-L intervals tested in the coordinates of a third strip. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def marked (p L r d i : ℕ) : Bool :=
  let z := r*(p+i-d)%p
  decide (0 < z ∧ z ≤ L)

def wedgeTest (p L M r s K : ℕ) : Bool :=
  (List.range M).all fun d => (List.range M).all fun e =>
    decide (K ≤ (List.range M).countP (fun i => marked p L r d i || marked p L s e i))

def strip (p L a : ℕ) (x : ℤ) : Finset ℕ :=
  (Finset.range L).image (fun i : ℕ => gridResidue a p (x+i))

theorem wedge_count (p L M r s K : ℕ) (h : wedgeTest p L M r s K = true)
    (d e : ℕ) (hd : d < M) (he : e < M) :
    K ≤ ((Finset.range M).filter fun i =>
      marked p L r d i || marked p L s e i).card := by
  unfold wedgeTest at h
  rw [List.all_eq_true] at h
  have h₁ := h d (List.mem_range.mpr hd)
  rw [List.all_eq_true] at h₁
  have hh := of_decide_eq_true (h₁ e (List.mem_range.mpr he))
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter _),List.toFinset_filter] at hh
  have h₂ : (List.range M).toFinset = Finset.range M := by ext; simp
  rw [h₂] at hh
  exact hh

theorem wedge_mark (p L r d i : ℕ) (x : ℤ) (hp : 0 < p)
    (hd : d < p) (hL : L ≤ p)
    (hmax : (x+(r : ℤ)*i) % p ≤ (x+(r : ℤ)*d) % p)
    (h : marked p L r d i = true) :
    (x+(r : ℤ)*i) % p < L := by
  let a := x+(r : ℤ)*i
  let b := x+(r : ℤ)*d
  let c := (r : ℤ)*(p+(i : ℤ)-d)
  have h₁ : 0 < c % p ∧ c % p ≤ L := by
    have he : c = ((r*(p+i-d) : ℕ) : ℤ) := by
      unfold c
      rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add]
    rw [he]
    unfold marked at h
    exact_mod_cast of_decide_eq_true h
  have ha := Int.emod_nonneg a (show (p : ℤ) ≠ 0 by omega)
  have hb := Int.emod_lt_of_pos b (show (0 : ℤ) < p by omega)
  have hv : (p : ℤ) ∣ a%p - b%p + p - c%p := by
    refine ⟨b / p - a / p + 1 + c / p - r,?_⟩
    have h₀ : c = a-b+(p : ℤ)*r := by unfold c a b; ring
    linear_combination Int.emod_add_mul_ediv a (p : ℤ) -
      Int.emod_add_mul_ediv b (p : ℤ) - Int.emod_add_mul_ediv c (p : ℤ) - h₀
  change a % p ≤ b % p at hmax
  change a % p < L
  have h₂ := Int.eq_zero_of_abs_lt_dvd hv (by rw [abs_lt]; omega)
  omega

theorem strip_predecessor (p L M a c r : ℕ) (x y : ℤ)
    (hp : 0 < p) (hM : 0 < M) (hML : M ≤ L) (hle : L ≤ p)
    (ha : a.Coprime p) (hc : c.Coprime p)
    (hr : (p : ℤ) ∣ (a : ℤ) - r*c) :
    ∃ d < M, ∀ i : ℕ, i < M ∧ marked p L r d i = true →
      gridResidue c p (x+i) ∈ strip p L a y := by
  let z := (r : ℤ)*x-y
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image (Finset.range M)
    (fun i => (z+(r : ℤ)*i) % p) ⟨0,Finset.mem_range.mpr hM⟩
  refine ⟨d,Finset.mem_range.mp hd,?_⟩
  intro i hi
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,hv⟩ := gridResidue_solution c p hc hp (x+i)
  let m := z+(r : ℤ)*i
  have hlo := Int.emod_nonneg m (show (p : ℤ) ≠ 0 by omega)
  have hhi : m % p < L := wedge_mark p L r d i z hp
    ((Finset.mem_range.mp hd).trans_le (hML.trans hle)) hle (hm i (Finset.mem_range.mpr hi.1)) hi.2
  refine Finset.mem_image.mpr ⟨(m%p).toNat,Finset.mem_range.mpr (by omega),?_⟩
  apply solution_gridResidue a p ha (gridResidue_lt c p hp (x+i)) _
    (u*gridResidue c p (x+i) + r*v + m / p)
  rw [Int.toNat_of_nonneg hlo]
  have h₀ := Int.emod_add_mul_ediv m (p : ℤ)
  unfold m z at h₀ ⊢
  linear_combination (gridResidue c p (x+i) : ℤ)*hu + (r : ℤ)*hv - h₀

#print axioms wedge_count
#print axioms wedge_mark
#print axioms strip_predecessor
end R9Corank
