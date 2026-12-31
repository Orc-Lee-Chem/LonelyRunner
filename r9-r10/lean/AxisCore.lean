import AxisWindow
import FibreCriterion

/-! A second criterion, designed for the opposite regime: the small side
may have numerous short internal relations, even identical residues. -/
noncomputable section
namespace GB18.Axis
open Finset PrimeBlockTools GB18.Mesh GB18.Multi
open scoped Classical
set_option maxHeartbeats 800000

variable {N p K : ℕ} {ι : Type} {v : ι → ℕ} {A B : Finset ι}

theorem clear_center (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (s : ℝ) (hk : K ≤ 12) (ha : (40+7*K)*A.card < 20*N)
    (hu : ∀ i ∈ A, ¬p ∣ v i) :
    ∃ j₀ < p, ∀ i ∈ A, j₀ ∉ eligibleGrid (v i) p (1/N+7*(K/(40*N:ℝ))) s := by
  let r := 1/N+7*(K/(40*N:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hn : (0:ℝ)<N := by positivity
  have hhalf : r < 1 / 2 := by
    have hh : (20:ℝ)≤N := by exact_mod_cast hN
    have hj : (K:ℝ)≤12 := by exact_mod_cast hk
    unfold r
    field_simp
    linarith
  have hc : ∀ a ∈ A.image v, a.Coprime p := by
    intro a ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact (hp.coprime_iff_not_dvd.mpr (hu i hi)).symm
  have he : (40+7*K)*(A.image v).card < 20*N :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) ha
  have hb := clear_budget hN hp' he
  have hcost := cost_of_overlap (A.image v) (fun _ => ∅) p s r hp.pos hr hhalf hc (by simpa [r] using hb)
  obtain ⟨j,hj,hout⟩ := exists_outside_discounted_union (A.image v)
    (fun a => eligibleGrid a p r s) (fun _ => ∅) p (by simp) hcost
  exact ⟨j,hj,fun i hi => hout _ (mem_image_of_mem v hi)⟩

theorem clear_window (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (s z : ℝ) (hk : 0 < K) (hk' : K ≤ 12)
    (hb : 41*(K+1)*B.card < 20*K*N) (u : ℕ) (hu : u.Coprime p)
    (he : ∀ i ∈ B, free2 p (20*N) u (v i)) :
    ∃ j ∈ eligibleGrid u p (K/(40*N:ℝ)) z, ∀ i ∈ B, j ∉ arc N p s (v i) := by
  let r := K/(40*N:ℝ)
  let W := eligibleGrid u p r z
  let E := fun i => W ∩ arc N p s (v i)
  have hn : (0:ℝ)<N := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hhalf : r < 1 / 2 := by
    have hh : (20:ℝ)≤N := by exact_mod_cast hN
    have hj : (K:ℝ)≤12 := by exact_mod_cast hk'
    unfold r
    field_simp
    linarith
  have hw : 2*p*r-1 ≤ (W.card:ℝ) := (eligibleGrid_card_bounds u p hu hp.pos hr hhalf z).1
  have htotal : 400*(N:ℝ)^2*(∑ i ∈ B, ((E i).card:ℝ)) ≤ B.card*(41*(K+1:ℝ)*p) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ B, (41*(K+1:ℝ)*p) := by
        exact sum_le_sum (fun i hi => window_upper hN hp.pos hk (by omega) u (v i) s z (he i hi))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hlt : ∑ i ∈ B, ((E i).card:ℝ) < W.card := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 400*N^2 by positivity)
    exact lt_of_le_of_lt htotal (lt_of_lt_of_le (fill_budget hN hp' hb)
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hlt' : ∑ i ∈ B, (E i).card < W.card := by exact_mod_cast hlt
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (B.biUnion E).card < W.card from lt_of_le_of_lt card_biUnion_le hlt')
  exact ⟨j,hj,fun i hi h => hout (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hj,h⟩⟩)⟩

def folded (p u : ℕ) (v : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∃ c n : ℤ, |c| ≤ 7 ∧ (v i:ℤ)=c*u+n*p

/-- All indices on the small side are in the signed first seven multiples of
one unit. Only the anchor needs to be separated from the other side. -/
theorem folded_window (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (s : ℝ) (hm : 5*(A.card+B.card) < 3*N)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (hu : ∀ i ∈ A, ¬p ∣ v i)
    (u : ℕ) (hc : u.Coprime p)
    (he : ∀ i ∈ B, free2 p (20*N) u (v i)) (hf : folded p u v A) :
    ∃ j < p, (∀ i ∈ A, j ∉ arc N p s (v i)) ∧ ∀ i ∈ B, j ∉ arc N p s (v i) := by
  obtain ⟨K,hk,hk',hb₁,hb₂⟩ := choose_window hm ha hb
  obtain ⟨j₀,hj₀,hw⟩ := clear_center hN hp hp' s hk' hb₁ hu
  obtain ⟨j,hj,hout⟩ := clear_window hN hp hp' s (-(j₀:ℝ)) hk hk' hb₂ u hc he
  refine ⟨j,mem_range.mp (mem_filter.mp hj).1,?_,hout⟩
  intro i hi hbad
  obtain ⟨c,n,h₁,h₂⟩ := hf i hi
  exact hw i hi (transport hp.pos h₁ h₂ hj hbad hj₀)

theorem folded_core {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}
    (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B) (hf : ∃ i ∈ A, folded p (v i) v A) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hp' := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  obtain ⟨hsize,_⟩ := unit_cut_totals hN hp hm hU hd s
  have hu : ∀ i ∈ A, ¬ p ∣ v i := by
    intro i hi
    have hi' : i ∈ units p v := by rw [← hU]; exact mem_union_left _ hi
    exact (mem_filter.mp hi').2
  obtain ⟨i,hi,hf⟩ := hf
  have hc := (hp.coprime_iff_not_dvd.mpr (hu i hi)).symm
  obtain ⟨j,hj,h₁,h₂⟩ := folded_window hN hp hp' s (by omega) ha hb hu (v i) hc (h i hi) hf
  change lonely N v
  by_contra ht
  have hcov := shift_cover hp.pos hz hU ht j hj
  have hend (D : Finset (Fin (N-1))) (hD : ∀ k ∈ D, j ∉ arc N p s (v k)) :
      hits D (grid N p v s) j = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact hD
  rw [hend A h₁,hend B h₂] at hcov
  omega

end GB18.Axis
