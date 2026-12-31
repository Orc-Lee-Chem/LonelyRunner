import PrimeBlockTools

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Round W times the actual clock to an arbitrary target, modulo the integers. -/
theorem round_unit (w p : ℕ) (s θ : ℝ) (hp : 0 < p) (hw : w.Coprime p) :
    ∃ j < p, ∃ k : ℤ,
      |(w : ℝ) * (((j : ℝ) + s) / (p : ℝ)) - k - θ| ≤ 1 / (2 * (p : ℝ)) := by
  let y := (p : ℝ) * θ - (w : ℝ) * s + 1 / 2
  let m := ⌊y⌋
  obtain ⟨k,hk⟩ := gridResidue_solution w p hw hp m
  let j := gridResidue w p m
  refine ⟨j, gridResidue_lt w p hp m, k, ?_⟩
  have hk' : (w : ℝ) * j - (p : ℝ) * k = m := by exact_mod_cast hk
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : (w : ℝ) * (((j : ℝ) + s) / (p : ℝ)) - k - θ =
      ((m : ℝ) + 1 / 2 - y) / (p : ℝ) := by
    rw [← hk']
    unfold y
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hp', show 1 / (2 * (p : ℝ)) = (1 / 2) / p by ring]
  apply div_le_div_of_nonneg_right _ hp'.le
  rw [abs_le]
  have h₁ : (m : ℝ) ≤ y := Int.floor_le y
  have h₂ : y < (m : ℝ) + 1 := Int.lt_floor_add_one y
  constructor <;> linarith

/-- A signed decomposition of one speed. -/
def Fold (p w v c : ℕ) (q : ℤ) : Prop :=
  (v : ℤ) = (w : ℤ) * c + p * q ∨ -(v : ℤ) = (w : ℤ) * c + p * q

def inflated (p c : ℕ) (r : ℝ) : ℝ := r + (c : ℝ) / (2 * p)

theorem lift_one (p w v c j : ℕ) (q k : ℤ) (s θ r : ℝ) (hp : 0 < p)
    (hv : Fold p w v c q)
    (hθ : |(w : ℝ) * (((j : ℝ) + s) / (p : ℝ)) - k - θ| ≤ 1 / (2 * (p : ℝ)))
    (hs : ∀ n : ℤ, inflated p c r < |(c : ℝ) * θ + q * s - n|) :
    ∀ l : ℤ, r < |(v : ℝ) * (((j : ℝ) + s) / (p : ℝ)) - l| := by
  let t := ((j : ℝ) + s) / (p : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpt : (p : ℝ) * t = (j : ℝ) + s := by unfold t; field_simp
  have hcore (l : ℤ) : r < |((w : ℝ) * c + p * q) * t - l| := by
    have hh := hs (l - (c : ℤ) * k - q * j)
    unfold inflated at hh
    push_cast at hh
    have he : (c : ℝ) * θ + (q : ℝ) * s - ((l : ℝ) - (c : ℝ) * k - (q : ℝ) * j) =
        (((w : ℝ) * c + p * q) * t - l) -
          (c : ℝ) * ((w : ℝ) * t - k - θ) := by
      linear_combination -(q : ℝ) * hpt
    rw [he] at hh
    have hb := lt_of_lt_of_le hh (abs_sub _ _)
    rw [abs_mul (c : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)] at hb
    have hc := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg (α := ℝ) c)
    change (c : ℝ) * |(w : ℝ) * t - k - θ| ≤ _ at hc
    rw [← mul_div_assoc (c : ℝ) 1, mul_one] at hc
    linarith only [hb,hc]
  intro l
  rcases hv with hv|hv
  · have h : (v : ℝ) = (w : ℝ) * c + p * q := by exact_mod_cast hv
    rw [h]
    exact hcore l
  · have h : -(v : ℝ) = (w : ℝ) * c + p * q := by exact_mod_cast hv
    have h' := hcore (-l)
    rw [← h, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] at h'
    exact h'

theorem strict_rho {r x : ℝ} (h : ∀ k : ℤ, r < |x - (k : ℝ)|) : r < rho x := by
  have h₀ := h ⌊x⌋
  have h₁ := h (⌊x⌋ + 1)
  push_cast at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))] at h₀
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one x).le)] at h₁
  unfold rho Int.fract
  exact lt_min h₀ (by linarith only [h₁])

#print axioms round_unit
#print axioms lift_one
#print axioms strict_rho
end R9Corank
