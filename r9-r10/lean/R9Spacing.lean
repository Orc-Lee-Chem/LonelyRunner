import R9Envelope

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def separatedSteps (N p T : ℕ) (z : ℤ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ T → 2*(p : ℤ) < (N : ℤ) * depth p ((a : ℤ)*z)

def killed (N p k j L b : ℕ) (s : ℝ) : Finset ℕ :=
  (Finset.range (L+1)).filter fun i : ℕ =>
    ∃ n : ℤ, |(b : ℝ)*orbitPoint p k j s i - n| ≤ 1/(N : ℝ)

theorem spaced_pair (N p k j L T b : ℕ) (s : ℝ) (z : ℤ)
    (hn : 0 < N) (hp : 0 < p) (hz : (p : ℤ) ∣ (b : ℤ)*k-z)
    (hs : separatedSteps N p T z)
    (i h : ℕ) (hi : i ∈ killed N p k j L b s) (hh : h ∈ killed N p k j L b s)
    (hlt : i < h) : T < h-i := by
  by_contra! hle
  obtain ⟨ni,hi'⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨nh,hh'⟩ := (Finset.mem_filter.mp hh).2
  obtain ⟨q,hq⟩ := hz
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hq' : (b : ℝ)*k-z = (p : ℝ)*q := by exact_mod_cast hq
  have h₀ : 2*(p : ℝ) < (N : ℝ) * (depth p (((h-i : ℕ) : ℤ)*z) : ℝ) := by
    exact_mod_cast hs (h-i) (by omega) hle
  have h₁ := depth_gap p (((h-i : ℕ) : ℤ)*z)
    (nh - ni - ((h-i : ℕ) : ℤ)*q) hp
  have h₂ : (2 : ℝ) / N < (depth p (((h-i : ℕ) : ℤ)*z) : ℝ) / p := by
    rw [div_lt_div_iff₀ hn' hp']
    linarith only [h₀]
  have h₃ := h₂.trans_le h₁
  push_cast [hlt.le] at h₃
  have he : (((h : ℝ) - i)*z) / p - ((nh : ℝ) - ni - ((h : ℝ) - i)*q) =
      ((b : ℝ)*orbitPoint p k j s h - nh) - ((b : ℝ)*orbitPoint p k j s i - ni) := by
    unfold orbitPoint
    field_simp
    linear_combination -((h : ℝ)-i)*hq'
  rw [he] at h₃
  have h₄ := (abs_sub ((b : ℝ)*orbitPoint p k j s h - nh)
    ((b : ℝ)*orbitPoint p k j s i - ni)).trans (add_le_add hh' hi')
  rw [← add_div, one_add_one_eq_two] at h₄
  exact h₃.not_ge h₄

theorem spaced_cap (N p k j L T b : ℕ) (s : ℝ) (z : ℤ)
    (hn : 0 < N) (hp : 0 < p) (hz : (p : ℤ) ∣ (b : ℤ)*k-z)
    (hs : separatedSteps N p T z) :
    (killed N p k j L b s).card ≤ L/(T+1)+1 := by
  let S := killed N p k j L b s
  let f (i : ℕ) := i/(T+1)
  have hlt : ∀ i ∈ S, ∀ h ∈ S, i < h → f i < f h := by
    intro i hi h hh ih
    have hg := spaced_pair N p k j L T b s z hn hp hz hs i h hi hh ih
    change f i + 1 ≤ h/(T+1)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < T+1)).mpr
    have h₀ := Nat.div_mul_le_self i (T+1)
    unfold f
    have h₁ : i+(T+1) ≤ h := by omega
    nlinarith only [h₀,h₁]
  have hinj : Set.InjOn f S := by
    intro i hi h hh he
    rcases lt_trichotomy i h with h₀|h₀|h₀
    · exact ((hlt i hi h hh h₀).ne he).elim
    · exact h₀
    · exact ((hlt h hh i hi h₀).ne he.symm).elim
  have hsub : S.image f ⊆ Finset.range (L/(T+1)+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    have h₀ := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_range] at hh
  exact hh

#print axioms spaced_pair
#print axioms spaced_cap
end R9Corank
