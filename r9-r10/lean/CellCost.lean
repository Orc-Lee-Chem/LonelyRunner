import GapCells

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

theorem miss_block {M D Q l h : ℕ} (hm : 0 < M)
    (hd : 0 < D) (hq : 0 < Q) (hcop : D.Coprime Q)
    (hl : l < h) (hh : h-l < M) :
    ∃ F : Finset ℕ, (F.card:ℝ)*M ≤ (Q:ℝ)*↑(h-l)+M ∧
      ∀ α ∈ range Q, (l:ℝ) ≤ M*Int.fract (D*((α:ℝ)/Q)) →
        (M:ℝ)*Int.fract (D*((α:ℝ)/Q)) ≤ h → α ∈ F := by
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hQ : (0:ℝ) < Q := by exact_mod_cast hq
  have hl' : (l:ℝ) < h := by exact_mod_cast hl
  have hh' : (h:ℝ)-l < M := by
    have h : (↑(h-l):ℝ) < M := by exact_mod_cast hh
    rw [Nat.cast_sub hl.le] at h
    exact h
  let z := -(((h:ℝ)+l)*Q/(2*M*D))
  let r := ((h:ℝ)-l)/(2*M)
  have hr : 0 ≤ r := div_nonneg (by linarith only [hl']) (by positivity)
  have hr' : r < 1/2 := by
    unfold r
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
    linarith only [hh']
  refine ⟨eligibleGrid D Q r z,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right (eligibleGrid_card_bounds D Q hcop hq hr hr' z).2 hM.le).trans
    rw [Nat.cast_sub hl.le]
    unfold r
    apply le_of_eq
    field_simp
  intro α ha hlo hhi
  let x := (D:ℝ)*(α/Q)
  refine mem_filter.mpr ⟨ha,⌊x⌋,?_⟩
  have heq : (D:ℝ)*((α+z)/Q)-⌊x⌋ = Int.fract x - ((h:ℝ)+l)/(2*M) := by
    rw [Int.fract]
    unfold z x
    field_simp
    ring
  change (l:ℝ) ≤ M*Int.fract x at hlo
  change (M:ℝ)*Int.fract x ≤ h at hhi
  rw [heq,abs_le]
  unfold r
  constructor <;> field_simp <;> linarith only [hlo,hhi]

#check miss_block
#print axioms miss_block

end GB18.Drift
