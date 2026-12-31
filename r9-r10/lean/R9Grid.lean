import R9Lift

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- For an arbitrary offset, count an arc of radius R on a coprime d-grid. -/
theorem one_cap (c d K : ℕ) (R α : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hcd : c.Coprime d) (hR : 0 ≤ R) (hK : 2 * (d : ℝ) * R < K) :
    ((Finset.range d).filter fun j : ℕ =>
      ∃ n : ℤ, |(c : ℝ) * ((j : ℝ) / d) + α - n| ≤ R).card ≤ K := by
  let z := (d : ℝ) * α / c
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have he : ((Finset.range d).filter fun j : ℕ =>
      ∃ n : ℤ, |(c : ℝ) * ((j : ℝ) / d) + α - n| ≤ R) =
      eligibleGrid c d R z := by
    ext j
    have hh : (c : ℝ) * ((j : ℝ) / d) + α = (c : ℝ) * (((j : ℝ) + z) / d) := by
      unfold z
      field_simp
    unfold eligibleGrid
    rw [Finset.mem_filter, Finset.mem_filter, hh]
    rfl
  rw [he, eligibleGrid_eq_image c d hcd hd R z]
  apply Finset.card_image_le.trans
  have hr := integerWindow_card_bounds (show -((d : ℝ)*R)-(c : ℝ)*z ≤
      (d : ℝ)*R-(c : ℝ)*z by linarith [mul_nonneg hd'.le hR])
  have hk : ((integerWindow (-((d : ℝ)*R)-(c : ℝ)*z)
      ((d : ℝ)*R-(c : ℝ)*z)).card : ℝ) < (K : ℝ) + 1 := by linarith [hr.2]
  exact Nat.le_of_lt_succ (by exact_mod_cast hk)

/-- No cancellation to an integer is possible at this rational point. -/
theorem rational_gap (c d j : ℕ) (hd : 0 < d) (hn : ¬ d ∣ c * j) (n : ℤ) :
    1 / (d : ℝ) ≤ |(c : ℝ) * ((j : ℝ) / d) - n| := by
  have h : (c : ℤ)*j-(d : ℤ)*n ≠ 0 := by
    intro he
    have hv : (d : ℤ) ∣ ((c * j : ℕ) : ℤ) := ⟨n,by push_cast; exact sub_eq_zero.mp he⟩
    exact hn (by exact_mod_cast hv)
  have hh : (1 : ℤ) ≤ |(c : ℤ)*j-(d : ℤ)*n| := by
    have hp := abs_pos.mpr h
    omega
  have hh' : (1 : ℝ) ≤ |(c : ℝ)*j-(d : ℝ)*n| := by exact_mod_cast hh
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (c : ℝ) * ((j : ℝ) / d) - n = ((c : ℝ)*j-(d : ℝ)*n) / d by
        field_simp, abs_div, abs_of_pos hd']
  exact div_le_div_of_nonneg_right hh' hd'.le

/-- Auxiliary-grid certificate. The main group has small drift modulo integers.
Exception costs may vary with the folded coefficient. -/
theorem auxiliary_grid (B E S : Finset ℕ) (d : ℕ) (c K : ℕ → ℕ) (α R : ℕ → ℝ)
    (hd : 0 < d) (hS : S ⊆ Finset.range d)
    (hmain : ∀ i ∈ B, i ∉ E → (∀ j ∈ S, ¬ d ∣ c i * j) ∧
      ∃ k : ℤ, R i + |α i - k| < 1 / (d : ℝ))
    (hexc : ∀ i ∈ E, 0 < c i ∧ (c i).Coprime d ∧ 0 ≤ R i ∧
      2 * (d : ℝ) * R i < K i)
    (hbudget : ∑ i ∈ E, K i < S.card) :
    ∃ j ∈ S, ∀ i ∈ B, ∀ n : ℤ, R i < |(c i : ℝ)*((j : ℝ) / d) + α i - n| := by
  let bad (i : ℕ) := (Finset.range d).filter fun j : ℕ =>
    ∃ n : ℤ, |(c i : ℝ)*((j : ℝ) / d) + α i - n| ≤ R i
  have hb : (E.biUnion bad).card < S.card := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le.trans _) hbudget
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hc,hcd,hr,hk⟩ := hexc i hi
    exact one_cap _ _ _ _ _ hd hc hcd hr hk
  obtain ⟨j,hj,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  refine ⟨j,hj,?_⟩
  intro i hi n
  by_cases he : i ∈ E
  · by_contra! h
    exact hout (Finset.mem_biUnion.mpr ⟨i,he,Finset.mem_filter.mpr ⟨hS hj,n,h⟩⟩)
  · obtain ⟨ha,k,hk⟩ := hmain i hi he
    have hh := rational_gap (c i) d j hd (ha j hj) (n - k)
    push_cast at hh
    rw [show (c i : ℝ)*((j : ℝ) / d) - ((n : ℝ) - k) =
        ((c i : ℝ)*((j : ℝ) / d) + α i - n) - (α i - k) by ring] at hh
    linarith only [hk,hh.trans (abs_sub _ _)]

#print axioms one_cap
#print axioms rational_gap
#print axioms auxiliary_grid
end R9Corank
