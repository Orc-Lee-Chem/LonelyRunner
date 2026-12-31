import R9Core

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Numerator of distance to the nearest integer on a d-grid. -/
def depth (d : ℕ) (z : ℤ) : ℤ :=
  min (z % (d : ℤ)) ((d : ℤ) - z % (d : ℤ))

theorem depth_le (d : ℕ) (z n : ℤ) (hd : 0 < d) :
    depth d z ≤ |z - d*n| := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hdiv := Int.emod_add_mul_ediv z (d : ℤ)
  unfold depth
  by_cases hn : n ≤ z / (d : ℤ)
  · apply (min_le_left _ _).trans
    apply le_trans _ (le_abs_self _)
    linarith only [hdiv,mul_le_mul_of_nonneg_left hn hd'.le]
  · have hn' : z / (d : ℤ) + 1 ≤ n := by omega
    apply (min_le_right _ _).trans
    apply le_trans _ (neg_le_abs _)
    linarith only [hdiv,mul_le_mul_of_nonneg_left hn' hd'.le]

theorem depth_one (d : ℕ) (z : ℤ) (hd : 0 < d) (hn : ¬ (d : ℤ) ∣ z) :
    1 ≤ depth d z := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h₀ := Int.emod_nonneg z hd'.ne'
  have h₁ := Int.emod_lt_of_pos z hd'
  have h₂ : z % (d : ℤ) ≠ 0 := fun h => hn (Int.dvd_of_emod_eq_zero h)
  unfold depth
  omega

theorem depth_gap (d : ℕ) (z n : ℤ) (hd : 0 < d) :
    (depth d z : ℝ) / d ≤ |(z : ℝ) / d - n| := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (depth d z : ℝ) ≤ |(z : ℝ) - d*n| := by exact_mod_cast depth_le d z n hd
  rw [show (z : ℝ) / d - n = ((z : ℝ) - d*n) / d by field_simp, abs_div, abs_of_pos hd']
  exact div_le_div_of_nonneg_right h hd'.le

/-- Two integer labels A and J on the auxiliary grid suffice, with no bound on
the denominator d and no common-slope hypothesis. -/
theorem integer_grid {ι : Type} [Fintype ι] (N p w d A J : ℕ) (v : ι → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hN : 0 < N) (hp : 0 < p) (hw : w.Coprime p) (hd : 0 < d) (hA : 0 < A)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hu : ∀ u ∈ divided p v, (d : ℤ) < (N : ℤ) * depth d ((u : ℤ) * A))
    (hb : ∀ b ∈ remaining p v, (d : ℤ) * (2 * p + (c b : ℤ)*N) <
      2 * (p : ℤ) * N * depth d ((c b : ℤ)*J + q b * A)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : safePhase N p v ((A : ℝ) / d) := by
    refine ⟨div_pos (by exact_mod_cast hA) hd',?_⟩
    intro u hu' n
    have hh : (d : ℝ) < (N : ℝ) * (depth d ((u : ℤ) * A) : ℝ) := by
      exact_mod_cast hu u hu'
    have h := depth_gap d ((u : ℤ) * A) n hd
    rw [Int.cast_mul,Int.cast_natCast, Int.cast_natCast, mul_div_assoc] at h
    apply lt_of_lt_of_le _ h
    rw [div_lt_div_iff₀ hn' hd']
    linarith only [hh]
  apply target_transfer N p w v c q ((A : ℝ) / d) ((J : ℝ) / d) hp hw hs hf
  intro b hb' n
  let z := (c b : ℤ)*J + q b*A
  have hh : (d : ℝ) * (2 * p + (c b : ℝ)*N) <
      2 * (p : ℝ) * N * (depth d z : ℝ) := by exact_mod_cast hb b hb'
  have h := depth_gap d z n hd
  have he : (z : ℝ) / d =
      (c b : ℝ) * ((J : ℝ) / d) + (q b : ℝ) * ((A : ℝ) / d) := by
    unfold z
    push_cast
    ring
  rw [he] at h
  apply lt_of_lt_of_le _ h
  unfold inflated
  field_simp
  linarith only [hh]

theorem short_grid {ι : Type} [Fintype ι] (N p w d J : ℕ) (v : ι → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hp : 0 < p) (hw : w.Coprime p) (hd : 0 < d) (hN : d < N)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hu : ∀ u ∈ divided p v, ¬ d ∣ u)
    (hheight : ∀ b ∈ remaining p v, d * (2 * p + c b*N) < 2*p*N)
    (hJ : ∀ b ∈ remaining p v, ¬ (d : ℤ) ∣ ((c b : ℤ)*J + q b)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  apply integer_grid N p w d 1 J v c q (hd.trans hN) hp hw hd (by decide) hf
  · intro u hu'
    rw [Nat.cast_one, mul_one]
    have h₀ : (d : ℤ) < N := by exact_mod_cast hN
    have h₁ := depth_one d (u : ℤ) hd (by exact_mod_cast hu u hu')
    exact h₀.trans_le (le_mul_of_one_le_right (Int.natCast_nonneg _) h₁)
  · intro b hb
    rw [Nat.cast_one,mul_one]
    have h₀ : (d : ℤ) * (2 * p + (c b : ℤ)*N) < 2 * (p : ℤ) * N := by
      exact_mod_cast hheight b hb
    have h₁ := depth_one d _ hd (hJ b hb)
    have h₂ : 0 ≤ 2 * (p : ℤ) * N := by exact_mod_cast Nat.zero_le (2*p*N)
    exact h₀.trans_le (le_mul_of_one_le_right h₂ h₁)

/-- The main denominator in this criterion is independent of p. There are no
coprimality hypotheses on the original nondivisible speeds modulo d. -/
theorem short_grid_auto {ι : Type} [Fintype ι] (N p w d : ℕ) (v : ι → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hp : 0 < p) (hw : w.Coprime p) (hN : d < N) (hsize : (remaining p v).card < d)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hu : ∀ u ∈ divided p v, ¬ d ∣ u)
    (hheight : ∀ b ∈ remaining p v, d * (2 * p + c b*N) < 2*p*N)
    (hc : ∀ b ∈ remaining p v, (c b).Coprime d) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let F (b : ℕ) := gridResidue (c b) d (-(q b))
  have hs : ((remaining p v).image F).card < (Finset.range d).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt hsize
  obtain ⟨J,hJ,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hJ' := Finset.mem_range.mp hJ
  apply short_grid N p w d J v c q hp hw (by omega) hN hf hu hheight
  intro b hb hdvd
  obtain ⟨n,hn⟩ := hdvd
  have he : F b = J := solution_gridResidue (c b) d (hc b hb) hJ' _ n (by linarith)
  exact hout (Finset.mem_image.mpr ⟨b,hb,he⟩)

#print axioms depth_le
#print axioms depth_one
#print axioms depth_gap
#print axioms integer_grid
#print axioms short_grid
#print axioms short_grid_auto
end R9Corank
