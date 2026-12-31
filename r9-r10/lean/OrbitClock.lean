import OrbitCount

/-! Arbitrary integral drifts with one common signed unit residue. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

/-- Eleven nondivisible speeds may have completely arbitrary and
repeated drifts. The modulus need not be prime. -/
theorem signed_twenty {p w : ℕ} {v : Fin 19 → ℕ}
    (hp : 1000 ≤ p) (hw : w.Coprime p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hf : ∀ b∈remaining p v, ∃ d : ℤ, Fold p w b 1 d) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨g,A,d₀,hg,hz,hc,hu,hfold⟩ := normalize_fold hm hf
  obtain ⟨s,hs,i,_,hgap⟩ := orbit_phase hg hz hc hu hv hm
  let r : ℝ := 0.050505
  let C := -r-((d₀:ℝ)+i*(g:ℝ))*s
  let X := C-(r-1/20)
  let Y := C+(r-1/20)
  have hwide : 1 < (p:ℝ)*(Y-X) := by
    have hh : (1000:ℝ) ≤ p := by exact_mod_cast hp
    rw [show Y-X=0.00101 by unfold Y X r; ring]
    linarith
  have horbit : ∀ b∈remaining p v, ∃ c : ℕ, ∃ d : ℤ,
      Fold p w b c d ∧ Band (1/20) c (d*s) X Y := by
    intro b hb
    obtain ⟨j,hj,hb'⟩ := hfold b hb
    refine ⟨1,d₀+j*(g:ℤ),hb',?_⟩
    intro t ht ht' n
    push_cast
    unfold X C r at ht
    unfold Y C r at ht'
    rcases le_abs.mp (hgap j hj n) with h|h
    · apply lt_of_lt_of_le _ (le_abs_self _)
      linarith only [ht,h]
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith only [ht',h]
  have h₁ : (1:ℝ)/(↑(20:ℕ):ℝ) = 1/20 := by norm_num
  simp only [← h₁] at horbit ⊢
  exact wide_unit 20 p w v s X Y (by omega) hw hs hwide horbit

#check signed_twenty
#print axioms signed_twenty

end GB18.Orbit
