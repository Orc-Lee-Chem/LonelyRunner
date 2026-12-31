import PrimeBlockTools
import SixCount

/-! Indexed vertical fibres. The local cross-cut intersection lower bound is explicit.
It is enough to assume the bound at one prescribed safe phase. -/
noncomputable section
namespace GB18.Multi
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000

variable {ι : Type}

def hits (S : Finset ι) (E : ι → Finset ℕ) (j : ℕ) :=
  (S.filter fun i => j ∈ E i).card

theorem hits_le (S : Finset ι) (E : ι → Finset ℕ) (j : ℕ) :
    hits S E j ≤ S.card := card_filter_le _ _

theorem total_hits (S : Finset ι) {p : ℕ} (E : ι → Finset ℕ)
    (hs : ∀ i, E i ⊆ range p) :
    ∑ j ∈ range p, hits S E j = ∑ i ∈ S, (E i).card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext j
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun h => hs i h)

theorem cross_hits (A B : Finset ι) {p : ℕ} (E : ι → Finset ℕ)
    (hs : ∀ i, E i ⊆ range p) :
    ∑ j ∈ range p, hits A E j * hits B E j =
    ∑ i ∈ A, ∑ k ∈ B, (E i ∩ E k).card := by
  simp only [hits, card_filter, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have aux : (range p).filter (fun j => j ∈ E i ∧ j ∈ E k) = E i ∩ E k := by
    ext j
    simp only [mem_filter,mem_inter]
    exact and_iff_right_of_imp (fun h => hs i h.1)
  rw [← aux, card_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ E i <;> simp [h]

def grid (N p : ℕ) (v : ι → ℕ) (s : ℝ) (i : ι) :=
  eligibleGrid (v i) p (1 / (N : ℝ)) s

def CrossFloor (N p : ℕ) (v : ι → ℕ) (s : ℝ) (A B : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ k ∈ B, 19*p ≤ 5*N^2*(grid N p v s i ∩ grid N p v s k).card

theorem grid_sub (N p : ℕ) (v : ι → ℕ) (s : ℝ) (i : ι) :
    grid N p v s i ⊆ range p := filter_subset _ _

theorem grid_first {N p : ℕ} (hN : 20 ≤ N) (hp : p.Prime)
    {v : ι → ℕ} (s : ℝ) (A : Finset ι) (ha : ∀ i ∈ A, ¬p ∣ v i) :
    N*(∑ j ∈ range p, hits A (grid N p v s) j) ≤ A.card*(2*p+N) := by
  rw [total_hits A _ (grid_sub N p v s), mul_sum]
  have hnr : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hh : 1 / (N : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hn (by norm_num)]; linarith
  calc
    _ ≤ ∑ _i ∈ A, (2*p+N) := by
      apply sum_le_sum
      intro i hi
      have h := (eligibleGrid_card_bounds (v i) p (hp.coprime_iff_not_dvd.mpr (ha i hi)).symm
        hp.pos (div_nonneg zero_le_one hn.le) hh s).2
      have h' := mul_le_mul_of_nonneg_left h hn.le
      rw [show (N : ℝ) * (2*p*(1/(N:ℝ))+1) = 2*p+N by field_simp] at h'
      unfold grid
      exact_mod_cast h'
    _ = _ := by simp

theorem grid_cross {N p : ℕ} {v : ι → ℕ} {s : ℝ} {A B : Finset ι}
    (h : CrossFloor N p v s A B) :
    19*A.card*B.card*p ≤
      5*N^2*(∑ j ∈ range p, hits A (grid N p v s) j * hits B (grid N p v s) j) := by
  rw [cross_hits A B _ (grid_sub N p v s), mul_sum]
  calc
    _ = ∑ _i ∈ A, ∑ _k ∈ B, 19*p := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum (h i hi)

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

def lonely (N : ℕ) (v : Fin (N-1) → ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ rho ((v i : ℝ) * t)

def units (p : ℕ) (v : Fin (N-1) → ℕ) := univ.filter (fun i => ¬ p ∣ v i)

theorem shift_cover (hp : 0 < p) (hz : safePhase N p v s)
    (hU : A ∪ B = units p v) (hf : ¬ lonely N v) :
    ∀ j < p, 1 ≤ hits A (grid N p v s) j + hits B (grid N p v s) j := by
  intro j hj
  by_contra! h
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  apply hf
  refine ⟨(j+s)/(p:ℝ), div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hz.1) hpR, ?_⟩
  intro i
  apply rho_of_all_integers
  intro k
  by_cases hi : p ∣ v i
  · have hd : v i / p ∈ divided p v :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have hh := (hz.2 (v i / p) hd (k-((v i / p : ℕ) : ℤ)*j)).le
    have he : (v i:ℝ) = (p:ℝ) * ((v i/p:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hi).symm
    push_cast at hh
    rw [he,show (p:ℝ) * ((v i/p:ℕ):ℝ) * ((j+s)/(p:ℝ)) - k =
        ((v i/p:ℕ):ℝ) * s - (k-((v i/p:ℕ):ℝ)*j) by field_simp; ring]
    exact hh
  · by_contra! hbad
    have hm : j ∈ grid N p v s i := mem_filter.mpr ⟨mem_range.mpr hj,k,hbad.le⟩
    have hAB : i ∈ A ∪ B := by rw [hU]; exact mem_filter.mpr ⟨mem_univ _,hi⟩
    rcases mem_union.mp hAB with ha|hb
    · have hpos : 0 < hits A (grid N p v s) j :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨ha,hm⟩⟩
      omega
    · have hpos : 0 < hits B (grid N p v s) j :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hb,hm⟩⟩
      omega

theorem unit_cut_totals (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B) (s : ℝ) :
    A.card + B.card = N-1-2*N/5 ∧
    N*(∑ j ∈ range p, (hits A (grid N p v s) j + hits B (grid N p v s) j)) ≤
      (A.card+B.card)*(2*p+N) := by
  constructor
  · have hc := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ v i)
    rw [hm, card_univ, Fintype.card_fin] at hc
    rw [← card_union_of_disjoint hd,hU]
    unfold units
    omega
  · have hu : ∀ i ∈ A ∪ B, ¬ p ∣ v i := by
      rw [hU]
      exact fun _ hi => (mem_filter.mp hi).2
    rw [sum_add_distrib, mul_add, add_mul]
    exact Nat.add_le_add (grid_first hN hp s A (fun i hi => hu i (mem_union_left _ hi)))
      (grid_first hN hp s B (fun i hi => hu i (mem_union_right _ hi)))

/-- Necessary condition at *every* safe phase, including rational ones. -/
theorem vertical_heavy (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : N ≤ 5*A.card) (hb : N ≤ 5*B.card)
    (hz : safePhase N p v s) (h : CrossFloor N p v s A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    p < 20*N^2*H.card ∧ 21 ≤ H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  obtain ⟨hsize,ht⟩ := unit_cut_totals hN hp hm hU hd s
  have hc := shift_cover hp.pos hz hU hf
  obtain ⟨h₁,h₂⟩ := many_heavy hp' (by omega) ha hb
    (fun j _ => hits_le A _ j) (fun j _ => hits_le B _ j) hc ht (grid_cross h)
  exact ⟨h₁,h₂,heavy_subset hc⟩

theorem vertical_six (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : N ≤ 5*A.card) (hb : N ≤ 5*B.card)
    (h : ∀ z, safePhase N p v z → CrossFloor N p v z A B) (hf : ¬ lonely N v) :
    ∃ z, safePhase N p v z ∧
      let E := grid N p v z
      let S := six p (hits A E) (hits B E)
      p < 20*N^2*S.card ∧ 21 ≤ S.card := by
  obtain ⟨z,hz⟩ := safe_phase_for_block N p hN v hv hm
  obtain ⟨h₁,h₂,hsub⟩ := vertical_heavy hN hp hp' hm hU hd ha hb hz (h z hz) hf
  have hle := card_le_card hsub
  exact ⟨z,hz,h₁.trans_le (Nat.mul_le_mul_left _ hle), h₂.trans hle⟩

end GB18.Multi
