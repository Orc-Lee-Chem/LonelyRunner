import QuadThreshold
import SparseRankCore

/-! Quadratic certificates at arbitrary N, using rows on at most three indices. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools Module
open scoped Classical
set_option maxHeartbeats 850000

variable {N p k : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

theorem quad_core (hN : 20 ≤ N) (hp : p.Prime) (hp' : 20*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B = units p v) (ha : 0 < A.card) (hb : 0 < B.card)
    (h : admissible N (A.card+B.card) (A.card*B.card))
    (ht : ∀ i ∈ B, sparseAway p (20*N) (20*N) 2 v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨f,c,hf,he⟩ := threshold_test hN ha hb h
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  change lonely N v
  by_contra hl
  have hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B, j ∈ arc N p s (v i) := by
    intro j hj
    have hh := shift_cover hp.pos hz hs hl j (mem_range.mp hj)
    by_contra! h'
    have h₁ : hits A (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_left _ hi)))
    have h₂ : hits B (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_right _ hi)))
    omega
  have hu : ∀ i ∈ A, (v i).Coprime p := by
    intro i hi
    have hi' : i ∈ units p v := by rw [← hs]; exact mem_union_left _ hi
    exact (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi').2).symm
  have hg : ArcMesh (20*N) 40 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have ho := linear_total s hp.pos hg hg hp' hu ht hf
    (by norm_num) (by simpa only [Finset.mem_union] using hc)
  norm_num only [Nat.cast_ofNat,Nat.cast_mul] at ho
  exact not_lt_of_ge (by simpa only [sub_self,zero_mul] using ho)
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp.pos) he)

theorem quad_corank_core (hN : 20 ≤ N) (hp : p.Prime) (hp' : 20*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hk : 0 < k)
    (hd : k < sparseCorank p (20*N) 3 v)
    (hg : k ≤ ((units p v).card+2-2*k)*(sparseCorank p (20*N) 3 v-k))
    (hc : admissible N (units p v).card (k*((units p v).card-k))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨A,B,hU,hAB,ha,hb,hf⟩ := sparse_dimension_cut (d:=2) hk hg hd
  rw [← hU,card_union_of_disjoint hAB] at hc
  apply quad_core hN hp hp' hv hm hU (by omega) (by omega) _ hf
  have hxy : k*(A.card+B.card-k) ≤ A.card*B.card := by
    zify [show k ≤ A.card+B.card by omega]
    zify at ha hb
    nlinarith
  exact lt_of_lt_of_le hc (Nat.add_le_add_left (Nat.mul_le_mul_left 82 hxy) _)

end GB18.Multi

