import R9Rational

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Realise an exact modular displacement at a positive base time. -/
theorem exact_shift {ι : Type} [Fintype ι] (N p w : ℕ) (v : ι → ℕ)
    (x : ℝ) (L : ℤ)
    (hp : 0 < p) (hw : w.Coprime p) (hx : 0 < x)
    (hu : ∀ a ∈ divided p v, ∀ n : ℤ, 1 / (N : ℝ) < |(a : ℝ) * (p*x) - n|)
    (hb : ∀ b ∈ remaining p v, ∃ c : ℤ, (p : ℤ) ∣ (b : ℤ) - w*c ∧
      ∀ n : ℤ, 1 / (N : ℝ) < |(b : ℝ)*x + (c : ℝ)*L/p - n|) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let j := gridResidue w p L
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨k,hk⟩ := gridResidue_solution w p hw hp L
  have hk' : (w : ℝ)*j - (p : ℝ)*k = L := by exact_mod_cast hk
  refine ⟨x + (j : ℝ) / p,
    add_pos_of_pos_of_nonneg hx (div_nonneg (Nat.cast_nonneg _) hp'.le),?_⟩
  intro i
  apply strict_rho
  intro n
  by_cases hi : p ∣ v i
  · let a := v i / p
    have ha : a ∈ divided p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
    have hh := hu a ha (n - (a : ℤ)*j)
    have h₁ : v i = p * a := (Nat.mul_div_cancel' hi).symm
    rw [h₁]
    push_cast at hh ⊢
    convert hh using 2
    field_simp
    ring
  · have hb' : v i ∈ remaining p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
    obtain ⟨c,⟨q,hq⟩,hh⟩ := hb _ hb'
    have hq' : (v i : ℝ) - (w : ℝ)*c = (p : ℝ)*q := by exact_mod_cast hq
    have h := hh (n - c*k - q*j)
    push_cast at h
    convert h using 2
    field_simp
    linear_combination (j : ℝ)*hq' + (c : ℝ)*hk'

/-- Displace the speeds hit by the denominator d. Those that miss d may
move by less than their original margin. -/
theorem displaced_grid {ι : Type} [Fintype ι] (N p w d : ℕ) (v : ι → ℕ) (L : ℕ)
    (hp : 0 < p) (hw : w.Coprime p) (hd : 0 < d) (hN : d < N)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ p * u)
    (hb : ∀ b ∈ remaining p v, ∃ c : ℤ, (p : ℤ) ∣ (b : ℤ) - w*c ∧
      (d ∣ b → 1 / (N : ℝ) < |(c : ℝ)| *L/p ∧ |(c : ℝ)| *L/p < 1 - 1/(N : ℝ)) ∧
      (¬ d ∣ b → |(c : ℝ)| *L/p < 1/(d : ℝ) - 1/(N : ℝ))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (d : ℝ) < N := by exact_mod_cast hN
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply exact_shift N p w v (1 / (d : ℝ)) L hp hw (div_pos one_pos hd')
  · intro a ha n
    have h := rational_gap (p*a) d 1 hd (by simpa using hu a ha) n
    push_cast at h
    have hh := one_div_lt_one_div_of_lt hd' hN'
    apply lt_of_lt_of_le hh
    convert h using 2
    ring
  · intro b hb'
    obtain ⟨c,hc,h₀,h₁⟩ := hb b hb'
    refine ⟨c,hc,?_⟩
    intro n
    let y := (c : ℝ)*(L : ℝ)/p
    have hy : |y| = |(c : ℝ)| *L/p := by
      unfold y
      rw [abs_div,abs_mul,abs_of_pos hp',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
    rw [Int.cast_natCast]
    change 1 / (N : ℝ) < |(b : ℝ) * (1 / (d : ℝ)) + y - n|
    have htri := abs_sub ((b : ℝ) * (1 / (d : ℝ)) + y - n) y
    rw [show (b : ℝ)*(1/(d : ℝ))+y-n-y = (b : ℝ)*(1/(d : ℝ))-n by ring] at htri
    by_cases h : d ∣ b
    · obtain ⟨hl,hr⟩ := h₀ h
      obtain ⟨a,ha⟩ := h
      have he : (b : ℝ) * (1 / (d : ℝ)) = a := by
        rw [ha,Nat.cast_mul]
        field_simp
      rw [he] at htri ⊢
      by_cases hn : (a : ℤ) = n
      · rw [← hn,Int.cast_natCast,add_sub_cancel_left,hy]
        exact hl
      · have ht : (1 : ℤ) ≤ |(a : ℤ)-n| := by
          have hp₀ := abs_pos.mpr (sub_ne_zero.mpr hn)
          omega
        have ht' : (1 : ℝ) ≤ |(a : ℝ)-n| := by exact_mod_cast ht
        linarith only [ht',hy,hr,htri]
    · have hgap := rational_gap b d 1 hd (by simpa using h) n
      rw [Nat.cast_one] at hgap
      linarith only [hy,h₁ h,hgap,htri]

#print axioms exact_shift
#print axioms displaced_grid
end R9Corank
