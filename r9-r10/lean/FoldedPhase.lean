import CircularSpacing

/-! Reserve one additional phase constraint to exclude nearly equally spaced centers. -/
namespace GB18.Multi
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 650000

variable {p : ℕ} {v : Fin 19 → ℕ} {A : Finset (Fin 19)}

theorem extra_phase (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (e : ℕ) (he : 0 < e) :
    ∃ s, safePhase 20 p v s ∧ ∀ k : ℤ, 1/20 < |(e:ℝ)*s-k| := by
  have ha : ∀ d ∈ divided p v, 0 < d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hdiv := (mem_filter.mp hi).2
    exact Nat.pos_of_mul_pos_left (show 0 < p * (v i / p) by rw [Nat.mul_div_cancel' hdiv]; exact hv i)
  have hc : (divided p v).card ≤ 8 := card_image_le.trans hm.le
  have hg : (insert e (divided p v)).card ≤ 9 := (card_insert_le ..).trans (by omega)
  obtain ⟨s,hs,hg'⟩ := exists_safe_phase (insert e (divided p v)) 20 (by decide)
    (by intro d hd; rcases mem_insert.mp hd with rfl|h <;> [exact he; exact ha _ h]) (by omega)
  norm_num only [Nat.cast_ofNat] at hg'
  refine ⟨s,⟨hs,?_⟩,hg' _ (mem_insert_self ..)⟩
  intro d hd k
  simpa only [Nat.cast_ofNat] using hg' _ (mem_insert_of_mem hd) k

theorem drift_forbidden (x : ℤ) (s : ℝ)
    (he : ∀ k : ℤ, 1/20 < |((10*x.natAbs:ℕ):ℝ)*s-k|)
    (h : ∃ k : ℤ, |10*Int.fract (-(x:ℝ)*s)-k| ≤ 1/20) : False := by
  obtain ⟨k,hk⟩ := h
  rw [Int.fract] at hk
  let l := 10*⌊-(x:ℝ)*s⌋+k
  have ha : (x.natAbs:ℝ) = |(x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases le_total 0 (x:ℝ) with hx|hx
  · rw [abs_of_nonneg hx] at ha
    have hg := he (-l)
    unfold l at hg
    push_cast at hg
    rw [ha,← abs_neg] at hg
    exact hg.not_ge (by convert hk using 2; ring)
  · rw [abs_of_nonpos hx] at ha
    have hg := he l
    unfold l at hg
    push_cast at hg
    rw [ha] at hg
    exact hg.not_ge (by convert hk using 2; ring)

theorem impossible_tight (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (ha : A.card ≤ 10) (d : Fin 19 → ℤ)
    (h₀ : ∃ i ∈ A, d i=0)
    (ht : ∀ s, safePhase 20 p v s → tight (A.image (fun i => Int.fract (-(d i:ℝ)*s)))) :
    False := by
  have hz (s : ℝ) : 0 ∈ A.image (fun i => Int.fract (-(d i:ℝ)*s)) := by
    obtain ⟨i,hi,h⟩ := h₀
    exact mem_image.mpr ⟨i,hi,by simp [h]⟩
  by_cases h : ∀ i ∈ A, d i = 0
  · obtain ⟨s,hs⟩ := safe_phase_for_block 20 p (by decide) v hv hm
    have hg := spacing_count (ht s hs) (hz s)
    have hsub : (A.image (fun i => Int.fract (-(d i:ℝ)*s))) ⊆ {0} := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      simp [h i hi]
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    omega
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    obtain ⟨s,hs,he⟩ := extra_phase hv hm (10*(d i).natAbs) (by omega)
    apply drift_forbidden (d i) s he
    exact spacing_pin (ht s hs) (hz s) (card_image_le.trans ha) (mem_image_of_mem _ hi)
      (Int.fract_nonneg _) (Int.fract_lt_one _).le

end GB18.Multi
