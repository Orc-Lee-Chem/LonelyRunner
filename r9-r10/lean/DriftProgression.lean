import PhaseChoice
import PhaseGaps

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

/-- The signed nondivisible speeds are covered by the progression
w + p*(d0+i*D), 0 ≤ i ≤ 10. No residue distinctness is needed. -/
theorem progression_twenty {p w D : ℕ} {d₀ : ℤ} {v : Fin 19 → ℕ}
    (hp : 400 < p) (hw : w.Coprime p) (hD : 0 < D)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hf : ∀ b ∈ remaining p v, ∃ i : ℕ, i ≤ 10 ∧ Fold p w b 1 (d₀+i*(D:ℤ))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨s,hs,hgood⟩ := choose_common hD hv hm
  obtain ⟨m,_,hgap⟩ := eleven_gap hgood
  let C := -(41/800) - ((d₀:ℝ)+m*(D:ℝ))*s
  let X := C-1/800
  let Y := C+1/800
  have hwide : 1 < (p:ℝ)*(Y-X) := by
    have h : (400:ℝ) < p := by exact_mod_cast hp
    unfold Y X
    linarith only [h]
  have horbit : ∀ b ∈ remaining p v, ∃ c : ℕ, ∃ q : ℤ,
      Fold p w b c q ∧ Band (1/20) c (q*s) X Y := by
    intro b hb
    obtain ⟨i,hi,hfold⟩ := hf b hb
    refine ⟨1,d₀+i*(D:ℤ),hfold,?_⟩
    intro t ht ht' n
    push_cast
    unfold X C at ht
    unfold Y C at ht'
    rcases le_abs.mp (hgap i hi n) with h|h
    · apply lt_of_lt_of_le _ (le_abs_self _)
      linarith only [ht,h]
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith only [ht',h]
  have h₁ : (1:ℝ)/(↑(20:ℕ):ℝ) = 1/20 := by norm_num
  simp only [← h₁] at horbit ⊢
  exact wide_unit 20 p w v s X Y (by omega) hw hs hwide horbit

#check progression_twenty
#print axioms progression_twenty

end GB18.Drift
