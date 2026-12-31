import R9Progression

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem signed_depth (p : ℕ) (x : ℤ) (hp : 0 < p) :
    ∃ n : ℤ, |x-(p : ℤ)*n| = depth p x := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h₀ := Int.emod_add_mul_ediv x (p : ℤ)
  have h₁ := Int.emod_nonneg x hp'.ne'
  have h₂ := Int.emod_lt_of_pos x hp'
  unfold depth
  by_cases h : x % (p : ℤ) ≤ p - x % (p : ℤ)
  · refine ⟨x/(p : ℤ),?_⟩
    rw [min_eq_left h,abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨x/(p : ℤ)+1,?_⟩
    rw [min_eq_right (not_le.mp h).le,abs_of_nonpos (by linarith)]
    linarith

/-- If d z is congruent to c, a small nonmultiple c enforces spacing. -/
theorem inverse_spacing (N p d T : ℕ) (z c : ℤ)
    (hp : 0 < p) (hz : (p : ℤ) ∣ (d : ℤ)*z-c)
    (hnd : ∀ a : ℕ, 0 < a → a ≤ T → ¬ (d : ℤ) ∣ (a : ℤ)*c)
    (hcost : 2*(p : ℤ)*d + (N : ℤ)*T* |c| < (N : ℤ)*p) :
    separatedSteps N p T z := by
  intro a ha hat
  obtain ⟨n,hn⟩ := signed_depth p ((a : ℤ)*z) hp
  let y := (a : ℤ)*z-(p : ℤ)*n
  have hy : (p : ℤ) ∣ (d : ℤ)*y-(a : ℤ)*c := by
    obtain ⟨q,hq⟩ := hz
    refine ⟨(a : ℤ)*q-(d : ℤ)*n,?_⟩
    unfold y
    linear_combination (a : ℤ)*hq
  have hne : (d : ℤ)*y-(a : ℤ)*c ≠ 0 := by
    intro he
    exact hnd a ha hat ⟨y,(sub_eq_zero.mp he).symm⟩
  have hlim : (p : ℤ) ≤ |(d : ℤ)*y-(a : ℤ)*c| := by
    by_contra! h
    exact hne (Int.eq_zero_of_abs_lt_dvd hy h)
  have ht := hlim.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg d),
      abs_of_nonneg (Int.natCast_nonneg a)] at ht
  change |y| = _ at hn
  rw [hn] at ht
  have hA := mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ T by exact_mod_cast hat) (abs_nonneg c)
  have h₀ := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg N)
  have h₁ := mul_le_mul_of_nonneg_left hA (Int.natCast_nonneg N)
  by_contra! h
  have h₂ := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg d)
  linarith only [hcost,h₀,h₁,h₂]

/-- Divide the main coefficients by d and rotate the entire progression
using the inverse of dw. The block quotients need satisfy no congruences. -/
theorem sparse_denominator (N p w d L : ℕ) (v : Fin (N-1) → ℕ)
    (E : Finset ℕ) (u c : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : p.Prime) (hw : (d*w).Coprime p)
    (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hmain : ∀ b ∈ remaining p v \ E, (p : ℤ) ∣ (b : ℤ) - d*w*u b)
    (hcost : ∑ b ∈ remaining p v \ E, envCost N p L (u b) < N*p)
    (he : ∀ b ∈ E, (p : ℤ) ∣ (b : ℤ) - w*c b ∧
      (∀ a : ℕ, 0 < a → a ≤ L → ¬ (d : ℤ) ∣ (a : ℤ)*c b) ∧
      2*(p : ℤ)*d + (N : ℤ)*L* |c b| < (N : ℤ)*p)
    (hbudget : E.card ≤ L) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let k := gridResidue (d*w) p 1
  obtain ⟨r,hr⟩ := gridResidue_solution (d*w) p hw hp.pos 1
  change ((d*w : ℕ) : ℤ)*k-(p : ℤ)*r = 1 at hr
  rw [Nat.cast_mul] at hr
  let z (b : ℕ) := if b ∈ E then (b : ℤ)*k else u b
  apply progression N p k L v E z hN hp hv hm _ _ _ hbudget
  · intro b hb
    by_cases h : b ∈ E
    · simp [z,h]
    · obtain ⟨q,hq⟩ := hmain b (Finset.mem_sdiff.mpr ⟨hb,h⟩)
      rw [show z b = u b by simp [z,h]]
      refine ⟨(u b)*r+(k : ℤ)*q,?_⟩
      linear_combination (k : ℤ)*hq+(u b)*hr
  · convert hcost using 1
    apply Finset.sum_congr rfl
    intro b hb
    simp [z,(Finset.mem_sdiff.mp hb).2]
  · intro b hb
    obtain ⟨⟨q,hq⟩,hnd,h₀⟩ := he b hb
    apply inverse_spacing N p d L (z b) (c b) hp.pos _ hnd h₀
    rw [show z b = (b : ℤ)*k by simp [z,hb]]
    refine ⟨(d : ℤ)*k*q+c b*r,?_⟩
    linear_combination (d : ℤ)*(k : ℤ)*hq+(c b)*hr

#print axioms signed_depth
#print axioms inverse_spacing
#print axioms sparse_denominator
end R9Corank
