import ForestNeighbours
import ForestCharge
import EndpointFloor
import SparseTriples

/-! Pair floors and triple caps for each local neighbourhood. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


variable {R : ι → Finset ι}

theorem edge_sum (hN : 20 ≤ N) (hp : 0<p) (hk : 3 ≤ k)
    (hR : ∀ y ∈ B, (R y).card=k-1 ∧ cone p (20*N) v y (R y)) (s : ℝ) :
    2432079*p*B.card*(k-1) ≤
      640000*N^2*(∑ j ∈ range p, edges B R (grid N p v s) j) := by
  let E := grid N p v s
  have hc (y) (hy : y ∈ B) : 2432079*p*(k-1) ≤
      640000*N^2*(∑ j ∈ range p, hits (R y) E j * hits {y} E j) := by
    obtain ⟨hr,hc⟩ := hR y hy
    rw [cross_hits _ _ _ (grid_sub N p v s),mul_sum]
    calc
      _ = ∑ _i ∈ R y, 2432079*p := by rw [sum_const,hr]; simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [sum_singleton]
        exact improved_floor hN hp s _ _ (hc.edge (by omega) (by omega) hi)
  have hh := sum_le_sum hc
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  unfold edges
  refine le_trans (le_of_eq ?_) hh
  ring

theorem wedge_sum (hN : 20 ≤ N) (hp : 0<p) (hk : 3 ≤ k)
    (hR : ∀ y ∈ B, (R y).card=k-1 ∧ cone p (20*N) v y (R y)) (s : ℝ) :
    8000*N^3*(∑ j ∈ range p, wedges B R (grid N p v s) j) ≤
      68921*p*B.card*(k-1)*(k-2) := by
  let E := grid N p v s
  have hc (y) (hy : y ∈ B) :
      8000*N^3*third p (hits (R y) E) (hits {y} E) ≤ 68921*p*(k-1)*(k-2) := by
    obtain ⟨hr,hc⟩ := hR y hy
    rw [mixed_count _ _ _ (grid_sub N p v s),mixedTriples,mul_sum]
    calc
      _ ≤ ∑ _i ∈ R y, 68921*p*(k-2) := by
        apply sum_le_sum
        intro i hi
        rw [mul_sum]
        calc
          _ ≤ ∑ _j ∈ (R y).erase i, 68921*p := by
            apply sum_le_sum
            intro j hj
            rw [sum_singleton]
            have h := mixed_upper hN hp s (v i) (v j) (v y)
              (hc.edge (by omega) (by omega) hi)
            rw [if_pos (hc i hi j hj),zero_mul,add_zero] at h
            exact h
          _ = _ := by
            rw [sum_const,smul_eq_mul,card_erase_of_mem hi,hr,Nat.sub_sub]
            ring
      _ = _ := by rw [sum_const,smul_eq_mul,hr]; ring
  have hh := sum_le_sum hc
  unfold third at hh
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  unfold wedges
  refine le_trans hh (le_of_eq ?_)
  ring

end GB18.Forest
