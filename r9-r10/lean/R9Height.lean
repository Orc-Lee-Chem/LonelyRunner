import R9Offset

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem integer_offset {ι : Type} [Fintype ι] (N p w d L : ℕ) (v : ι → ℕ)
    (hp : 0 < p) (hw : w.Coprime p) (hd : 0 < d) (hN : d < N)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ p * u)
    (hb : ∀ b ∈ remaining p v, ∃ c : ℤ, (p : ℤ) ∣ (b : ℤ) - w*c ∧
      (d ∣ b → (p : ℤ) < (N : ℤ)* |c| *L ∧ (N : ℤ)* |c| *L+p < (N : ℤ)*p) ∧
      (¬ d ∣ b → (d : ℤ)*((N : ℤ)* |c| *L+p) < (N : ℤ)*p)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hd.trans hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply displaced_grid N p w d v L hp hw hd hN hu
  intro b hb'
  obtain ⟨c,hc,h₀,h₁⟩ := hb b hb'
  refine ⟨c,hc,?_,?_⟩
  · intro h
    obtain ⟨hl,hr⟩ := h₀ h
    have hₗ : (p : ℝ) < (N : ℝ) * |(c : ℝ)| * L := by exact_mod_cast hl
    have hᵣ : (N : ℝ) * |(c : ℝ)| * L+p < (N : ℝ)*p := by exact_mod_cast hr
    constructor <;> field_simp <;> linarith only [hₗ,hᵣ]
  · intro h
    have hᵣ : (d : ℝ) * ((N : ℝ) * |(c : ℝ)| * L+p) < (N : ℝ)*p := by
      exact_mod_cast h₁ h
    field_simp
    linarith only [hᵣ]

/-- Every blocker of d moves outwards. For the other speeds we use the
common margin. We may choose either sign for each coefficient. -/
theorem offset_height {ι : Type} [Fintype ι] (N p w d h H : ℕ) (v : ι → ℕ)
    (hp : 0 < p) (hw : w.Coprime p) (hd : 0 < d) (hN : d < N)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ p * u)
    (hh : 0 < h)
    (hb : ∀ b ∈ remaining p v, ∃ c : ℤ, (p : ℤ) ∣ (b : ℤ) - w*c ∧
      |c| ≤ H ∧ (d ∣ b → (h : ℤ) ≤ |c|))
    (hcost : d * (N * H * (p / (N*h) + 1) + p) < N*p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let L := p / (N*h) + 1
  have hL : p < N*h*L := by
    exact Nat.lt_mul_div_succ p (Nat.mul_pos (hd.trans hN) hh)
  have hc : (d : ℤ) * ((N : ℤ)*H*L + p) < (N : ℤ)*p := by exact_mod_cast hcost
  apply integer_offset N p w d L v hp hw hd hN hu
  intro b hb'
  obtain ⟨c,hc',h₀,h₁⟩ := hb b hb'
  have hn := Int.natCast_nonneg N
  have hl := Int.natCast_nonneg L
  have h₂ : (d : ℤ) * ((N : ℤ)* |c| *L+p) < (N : ℤ)*p :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hn) hl)
      _) (Int.natCast_nonneg d)) hc
  refine ⟨c,hc',?_,fun _ => h₂⟩
  intro hdvd
  constructor
  · have hL' : (p : ℤ) < (N : ℤ)*h*L := by exact_mod_cast hL
    exact hL'.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁ hdvd) hn) hl)
  · have h₃ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    exact lt_of_le_of_lt (le_mul_of_one_le_left
      (add_nonneg (mul_nonneg (mul_nonneg hn (abs_nonneg c)) hl)
        (Int.natCast_nonneg p)) h₃) h₂

/-- Uniform in p. No restriction on the number of copies of a folded class. -/
theorem small_height {ι : Type} [Fintype ι] (N p w d H : ℕ) (v : ι → ℕ)
    (hp : N^2 < p) (hw : w.Coprime p) (hd : 0 < d) (hcost : d*(H+2) ≤ N)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ p * u)
    (hb : ∀ b ∈ remaining p v, ∃ c : ℤ, (p : ℤ) ∣ (b : ℤ) - w*c ∧
      0 < |c| ∧ |c| ≤ H) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  have hN : d < N := by nlinarith
  have hh : H ≤ N := by nlinarith
  have hp' : 0 < p := by omega
  apply offset_height N p w d 1 H v hp' hw hd hN hu (by decide)
  · intro b h
    obtain ⟨c,hc,h₁,h₂⟩ := hb b h
    exact ⟨c,hc,h₂,fun _ => by omega⟩
  · rw [mul_one]
    have h₀ : N*H < p := by nlinarith
    have h₁ := Nat.mul_div_le p N
    have h₂ : N*H*(p/N+1)+p < (H+2)*p := by
      nlinarith only [h₀,Nat.mul_le_mul_left H h₁]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ hd)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hcost

#print axioms integer_offset
#print axioms offset_height
#print axioms small_height
end R9Corank
