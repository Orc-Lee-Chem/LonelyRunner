import GapChain
import WidthTables

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- Arbitrary drift application of the new free-period start. -/
theorem eleven_clock (N p w m : ℕ) (v : Fin (N-1) → ℕ) (c : ℕ → ℕ) (d : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : 0 < p) (hw : w.Coprime p)
    (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hsize : m ≤ 10) (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 9087*c i ≤ 5000*c (i+1))
    (hmax : 100000*c m < 50006*p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (d i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  let C (i : ℕ) := (c i : ℝ)
  let U (i : ℕ) := (d i : ℝ)*s
  have hc' (i : ℕ) (hi : i ≤ m) : 0 < C i := by unfold C; exact_mod_cast hc i hi
  have hd' (i : ℕ) (hi : i < m) : 9087/5000*C i ≤ C (i+1) := by
    have h : 9087*C i ≤ 5000*C (i+1) := by unfold C; exact_mod_cast hd i hi
    linarith only [h]
  obtain ⟨X,Y,hxy,hall⟩ := eleven_band C U m hsize hc' hd'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hmax' : 100000*C m < 50006*p := by unfold C; exact_mod_cast hmax
  have hwide : 1 < (p : ℝ)*(Y-X) := by
    apply (mul_lt_mul_iff_right₀ (hc' m le_rfl)).mp
    linarith only [hmax',mul_le_mul_of_nonneg_left hxy hpos.le]
  apply wide_unit N p w v s X Y hp hw hs hwide
  intro b hb
  obtain ⟨i,hi,hb'⟩ := hf _ hb
  have hr : 1/(N : ℝ) ≤ 1/20 := by
    have hN' : (20 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) hN'
  exact ⟨c i,d i,hb',fun t ht ht' n => hr.trans_lt (hall i hi t ht ht' n)⟩

theorem twenty_free (p w m : ℕ) (v : Fin 19 → ℕ) (c : ℕ → ℕ) (d : ℕ → ℤ)
    (hp : 0 < p) (hw : w.Coprime p) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (hsize : m ≤ 10) (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 9087*c i ≤ 5000*c (i+1))
    (hmax : 2*c m ≤ p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (d i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  simpa using eleven_clock 20 p w m v c d le_rfl hp hw hv hm hsize hc hd (by omega) hf

theorem twenty1831 (p w m : ℕ) (v : Fin 19 → ℕ) (c : ℕ → ℕ) (d : ℕ → ℤ)
    (hp : 0 < p) (hw : w.Coprime p) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (hsize : m ≤ 10) (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 1831*c i ≤ 1000*c (i+1))
    (hmax : 5000*c m < 2509*p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (d i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  have hd' (i : ℕ) (hi : i < m) : 1831/1000*(c i : ℝ) ≤ c (i+1) := by
    have h : 1831*(c i : ℝ) ≤ 1000*c (i+1) := by exact_mod_cast hd i hi
    linarith only [h]
  have hmax' : (c m : ℝ) < 2509/5000*p := by
    have h : 5000*(c m : ℝ) < 2509*p := by exact_mod_cast hmax
    linarith only [h]
  simpa using clock_of_schedule eleven1831 20 p w m v c d le_rfl hp hw hv hm
    (by norm_num) hsize hc hd' hmax' hf

#check eleven_clock
#print axioms eleven_clock
#check twenty_free
#print axioms twenty_free
#check twenty1831
#print axioms twenty1831

end GB18.Ratio
