import PrimeBlockTools

noncomputable section
open scoped BigOperators Classical
namespace PrimeBlockTools

/- The modulus here is p times the denominator D, not just p.
   C contains representatives up to sign. No distinctness within B is needed
   beyond its representation as a finite set. -/
theorem signed_grid_lift
    (A B C : Finset ℕ) (p D : ℕ) (z r : ℝ) (l : ℤ)
    (hp : 0 < p) (hz : 0 < z) (hr : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hl : (D : ℝ) * z = (l : ℝ))
    (hA : ∀ d ∈ A, ∀ k : ℤ, r ≤ |(d : ℝ) * z - (k : ℝ)|)
    (hc : ∀ b ∈ C, b.Coprime p)
    (hB : ∀ a ∈ B, ∃ b ∈ C, ∃ m : ℤ,
      (a : ℤ) = b + (p : ℤ) * D * m ∨ (a : ℤ) = - (b : ℤ) + (p : ℤ) * D * m)
    (hcost : (C.card : ℝ) * (2 * p * r + 1) < p) :
    ∃ t : ℝ, 0 < t ∧
      (∀ d ∈ A, r ≤ rho (((p * d : ℕ) : ℝ) * t)) ∧
      (∀ a ∈ B, r ≤ rho ((a : ℝ) * t)) := by
  have hc' := cost_of_overlap C (fun _ => ∅) p z r hp hr hrhalf hc (by simpa using hcost)
  obtain ⟨j,hj,hout⟩ := exists_outside_discounted_union C
    (fun b => eligibleGrid b p r z) (fun _ => ∅) p (by simp) hc'
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let t : ℝ := ((j : ℝ) + z) / (p : ℝ)
  have ht : (p : ℝ) * t = (j : ℝ) + z := by
    unfold t
    field_simp
  have hrep : ∀ b ∈ C, ∀ k : ℤ, r ≤ |(b : ℝ) * t - (k : ℝ)| := by
    intro b hb k
    by_contra! h
    exact hout b hb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,k,h.le⟩)
  refine ⟨t, div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hz) hpR, ?_, ?_⟩
  · intro d hd
    apply rho_of_all_integers
    intro k
    have hh := hA d hd (k - (d : ℤ) * j)
    push_cast at hh ⊢
    rw [show (p : ℝ) * d * t - k =
        d * z - ((k : ℝ) - d * j) by linear_combination (d : ℝ) * ht]
    exact hh
  · intro a ha
    obtain ⟨b,hb,m,hm⟩ := hB a ha
    let u : ℤ := m * ((D : ℤ) * j + l)
    have hu : (p : ℝ) * D * m * t = (u : ℝ) := by
      unfold u
      push_cast
      linear_combination (D : ℝ) * m * ht + (m : ℝ) * hl
    apply rho_of_all_integers
    intro k
    rcases hm with hm | hm
    · have h' : (a : ℝ) = b + (p : ℝ) * D * m := by exact_mod_cast hm
      rw [h', add_mul, hu, show (b : ℝ)*t + u - k = b*t - ((k-u : ℤ) : ℝ) by
        push_cast
        ring]
      exact hrep b hb _
    · have h' : (a : ℝ) = - (b : ℝ) + (p : ℝ) * D * m := by exact_mod_cast hm
      rw [h', add_mul, hu, show - (b : ℝ)*t + u - k = -(b*t - ((u-k : ℤ) : ℝ)) by
        push_cast
        ring, abs_neg]
      exact hrep b hb _

end PrimeBlockTools
