import R9Grid

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Transfer a continuous target on the common unit to a real time. -/
theorem target_transfer {ι : Type} [Fintype ι] (N p w : ℕ) (v : ι → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ) (s θ : ℝ)
    (hp : 0 < p) (hw : w.Coprime p) (hs : safePhase N p v s)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (htarget : ∀ b ∈ remaining p v, ∀ n : ℤ,
      inflated p (c b) (1 / (N : ℝ)) <
        |(c b : ℝ)*θ + (q b : ℝ)*s - n|) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ) * t) := by
  obtain ⟨j,_,k,hk⟩ := round_unit w p s θ hp hw
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let t := ((j : ℝ) + s) / (p : ℝ)
  refine ⟨t,div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hs.1) hp',?_⟩
  intro i
  apply strict_rho
  by_cases h : p ∣ v i
  · intro l
    let a := v i / p
    have ha : a ∈ divided p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    have h₀ := hs.2 _ ha (l - (a : ℤ) * j)
    have h₁ : v i = p * a := (Nat.mul_div_cancel' h).symm
    rw [h₁]
    push_cast at h₀ ⊢
    rw [show (p : ℝ)*a*t - l = (a : ℝ)*s - ((l : ℝ) - (a : ℝ)*j) by
      unfold t
      field_simp
      ring]
    exact h₀
  · have hb : v i ∈ remaining p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    exact lift_one p w _ _ j _ k s θ _ hp (hf _ hb) hk (htarget _ hb)

/-- Sparse arbitrary drifts in addition to an approximately aligned group. -/
theorem sparse_drift {ι : Type} [Fintype ι] (N p w d : ℕ) (v : ι → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ) (s β : ℝ) (E : Finset ℕ)
    (hp : 0 < p) (hw : w.Coprime p) (hs : safePhase N p v s)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hc : ∀ b ∈ remaining p v, 0 < c b ∧ (c b).Coprime d ∧
      inflated p (c b) (1 / (N : ℝ)) < 1 / (d : ℝ))
    (hmain : ∀ b ∈ remaining p v, b ∉ E → ∃ k : ℤ,
      inflated p (c b) (1 / (N : ℝ)) +
        |(c b : ℝ)*β + (q b : ℝ)*s - k| < 1 / (d : ℝ))
    (hsize : 2 * E.card + 1 < d) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ) * t) := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let B := remaining p v
  let S := (Finset.range d).erase 0
  let R (b : ℕ) := inflated p (c b) (1 / (N : ℝ))
  let α (b : ℕ) := (c b : ℝ)*β + (q b : ℝ)*s
  have h₁ : ∀ i ∈ B, i ∉ E ∩ B → (∀ j ∈ S, ¬ d ∣ c i * j) ∧
      ∃ k : ℤ, R i + |α i - k| < 1 / (d : ℝ) := by
    intro i hi he
    refine ⟨?_, hmain i hi (fun hh => he (Finset.mem_inter.mpr ⟨hh,hi⟩))⟩
    intro j hj hm
    obtain ⟨hj₀,hj₁⟩ := Finset.mem_erase.mp hj
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj₀) (Finset.mem_range.mp hj₁))
      ((hc i hi).2.1.symm.dvd_of_dvd_mul_left hm)
  have h₂ : ∀ i ∈ E ∩ B, 0 < c i ∧ (c i).Coprime d ∧ 0 ≤ R i ∧
      2 * (d : ℝ) * R i < ((2 : ℕ) : ℝ) := by
    intro i hi
    obtain ⟨hi₀,hic,hgap⟩ := hc i (Finset.mem_inter.mp hi).2
    refine ⟨hi₀,hic,?_,?_⟩
    · unfold R inflated
      exact add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    · have hlt : R i * (d : ℝ) < 1 := (lt_div_iff₀ hd').mp hgap
      norm_num
      linarith
  have h₃ : ∑ _i ∈ E ∩ B, (2 : ℕ) < S.card := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hd),Finset.card_range,
      Finset.sum_const,smul_eq_mul]
    have hle : (E ∩ B).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨j,_,hj⟩ := auxiliary_grid B (E ∩ B) S d c (fun _ => 2) α R
    hd (Finset.erase_subset _ _) h₁ h₂ h₃
  apply target_transfer N p w v c q s (β + (j : ℝ) / d) hp hw hs hf
  intro b hb n
  have h := hj b hb n
  unfold α R at h
  convert h using 3
  ring

/-- A common exact slope on a main group. The exceptional set need not have
any slope structure. All points live in the original positive speed family. -/
theorem common_slope_core (N p w d : ℕ) (v : Fin (N-1) → ℕ)
    (c : ℕ → ℕ) (q : ℕ → ℤ) (L : ℝ) (E : Finset ℕ)
    (hN : 20 ≤ N) (hp : 0 < p) (hw : w.Coprime p) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hc : ∀ b ∈ remaining p v, 0 < c b ∧ (c b).Coprime d ∧
      inflated p (c b) (1 / (N : ℝ)) < 1 / (d : ℝ))
    (hmain : ∀ b ∈ remaining p v, b ∉ E → (q b : ℝ) = (c b : ℝ)*L)
    (hsize : 2 * E.card + 1 < d) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ) * t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  refine sparse_drift N p w d v c q s (-L*s) E hp hw hs hf hc ?_ hsize
  intro b hb he
  refine ⟨0,?_⟩
  rw [hmain b hb he,Int.cast_zero,sub_zero,
    show (c b : ℝ)*(-L*s)+(c b : ℝ)*L*s = 0 by ring,abs_zero,add_zero]
  exact (hc b hb).2.2

#print axioms target_transfer
#print axioms sparse_drift
#print axioms common_slope_core
end R9Corank
