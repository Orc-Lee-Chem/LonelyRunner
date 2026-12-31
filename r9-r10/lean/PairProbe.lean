import BandAverage
import SampleBound
import ProductMask

/-! A pair of adjacent low frequency Fejér masses and a high frequency majorant. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
set_option maxHeartbeats 850000

def soft (x : ℝ) :=
  (mass 20 (x+1/40) 0 + mass 20 (x+1/40) 1) * (1/400)

def hard (x : ℝ) := major 380 38 (x+1/20) * (1/380^2)

def lowerMean := sampled 400 (-1/20) (fun x => hard x * soft x)

theorem mass_total {M : ℕ} (hm : 2 ≤ M) (x : ℝ) :
    ∑ j ∈ range M, mass M x j = (M:ℝ)^2 := by
  have hu := mode_diag (free_mesh hm) x
  have he (j : ℕ) : loc M (-1) x j = node M x j := by
    unfold loc node
    push_cast
    ring
  simp only [Int.cast_zero,zero_mul,zero_div,e_zero,one_mul,he,mode_zero,sum_const,
    card_range,nsmul_eq_mul,mul_one] at hu
  apply Complex.ofReal_injective
  simpa only [mass,ofReal_sum,ofReal_pow,ofReal_natCast,ofReal_mul,pow_two] using hu

theorem soft_bounds (x : ℝ) : 0 ≤ soft x ∧ soft x ≤ 1 := by
  have hn : ∀ j, 0 ≤ mass 20 (x+1/40) j := fun _ => C_nonneg ..
  have hh := sum_le_sum_of_subset_of_nonneg (f:=mass 20 (x+1/40))
    (show range 2 ⊆ range 20 by exact range_mono (by decide)) (fun i _ _ => hn i)
  rw [mass_total (by decide),sum_range_succ,sum_range_one] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold soft
  constructor <;> linarith only [hn 0,hn 1,hh]

theorem hard_nonneg (x : ℝ) : 0 ≤ hard x :=
  mul_nonneg (major_nonneg ..) (by positivity)

theorem hard_inside {x : ℝ} (hl : -1/20 ≤ x) (hu : x ≤ 1/20) : 1 ≤ hard x := by
  have hh := major_inside (M:=380) (K:=38) (by decide) (by decide) (by decide)
    (x:=x+1/20) (by linarith) (by norm_num; linarith)
  norm_num only [Nat.cast_ofNat] at hh
  unfold hard
  linarith

theorem sample_score {j : ℕ} (hj : j ∈ range 41) :
    score j ≤ hard (ordinate 400 (-1/20) j) * soft (ordinate 400 (-1/20) j) := by
  let x := ordinate 400 (-1/20) j
  have hj' : (j:ℝ) ≤ 40 := by exact_mod_cast (show j≤40 from Nat.le_of_lt_succ (mem_range.mp hj))
  have hj₀ := Nat.cast_nonneg (α:=ℝ) j
  have hl : -1/20 ≤ x := by unfold x ordinate; norm_num; linarith
  have hu : x ≤ 1/20 := by unfold x ordinate; norm_num; linarith
  apply le_trans _ (le_mul_of_one_le_left (soft_bounds x).1 (hard_inside hl hu))
  have h₁ : 20 * node 20 (x+1/40) 0 = ((j:ℝ)-10)/20 := by
    unfold node x ordinate
    push_cast
    ring
  have h₂ : 20 * node 20 (x+1/40) 1 = ((j:ℝ)-30)/20 := by
    unfold node x ordinate
    push_cast
    ring
  have h₃ := lower_mass (node 20 (x+1/40) 0)
    (by rw [h₁,abs_le]; constructor <;> linarith)
  have h₄ := lower_mass (node 20 (x+1/40) 1)
    (by rw [h₂,abs_le]; constructor <;> linarith)
  rw [h₁] at h₃
  rw [h₂] at h₄
  unfold score soft mass
  linarith only [h₃,h₄]

theorem mean_bound : (858:ℝ)/10000 ≤ lowerMean := by
  have hh := score_bound.trans (sum_le_sum (s:=range 41) (fun _ hj => sample_score hj))
  have ht := hh.trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show 41≤400 by decide)) (fun _ _ _ =>
      mul_nonneg (hard_nonneg _) (soft_bounds _).1))
  unfold lowerMean sampled
  norm_num only [Nat.cast_ofNat]
  linarith only [ht]

theorem soft_band : band 20 (fun x => (soft x:ℂ)) := by
  simp only [soft,ofReal_mul,ofReal_add]
  simpa only [mul_comm _ ((1/400:ℝ):ℂ)] using
    ((band_mass 20 (1/40) 0).add (band_mass 20 (1/40) 1)).scale ((1/400:ℝ):ℂ)

theorem hard_band : band 380 (fun x => (hard x:ℂ)) := by
  simp only [hard,ofReal_mul]
  simpa only [mul_comm _ ((1/380^2:ℝ):ℂ)] using
    (band_major 380 38 (1/20)).scale ((1/380^2:ℝ):ℂ)

theorem joint_band : band 400 (fun x => ((hard x*soft x:ℝ):ℂ)) := by
  simp only [ofReal_mul]
  exact hard_band.mul soft_band (by decide)

end GB18.Band

