import BandBounds
noncomputable section
namespace GB18.ForestBands
open Finset GB18.Mesh GB18.Label GB18.Multi GB18.Forest Module
open scoped Classical
set_option maxHeartbeats 2200000

variable {N p q Q k : ℕ} {ι : Type} [DecidableEq ι] {B : Finset ι} {v : ι → ℕ}
variable {R : ι → Finset ι}

def pairCone (p M : ℕ) (v : ι → ℕ) (y : ι) (S : Finset ι) : Prop :=
  ∀ i ∈ S, free2 p M (v i) (v y)

theorem edge_sum (hN : 20 ≤ N) (hq : 0<q) (hp : 0<p)
    (hR : ∀ y ∈ B, (R y).card=k-1 ∧ pairCone p (q*N) v y (R y)) (s : ℝ) :
    numer q*p*B.card*(k-1) ≤
      4*q^4*N^2*(∑ j ∈ range p, edges B R (grid N p v s) j) := by
  let E := grid N p v s
  have hc (y) (hy : y ∈ B) : numer q*p*(k-1) ≤
      4*q^4*N^2*(∑ j ∈ range p, hits (R y) E j * hits {y} E j) := by
    obtain ⟨hr,hc⟩ := hR y hy
    rw [cross_hits _ _ _ (grid_sub N p v s),mul_sum]
    calc
      _ = ∑ _i ∈ R y, numer q*p := by rw [sum_const,hr]; simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [sum_singleton]
        exact edge_lower hN hq hp s (hc i hi)
  have hh := sum_le_sum hc
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  unfold edges
  refine le_trans (le_of_eq ?_) hh
  ring

theorem wedge_sum (hN : 20 ≤ N) (hq : 0<q) (hp : 0<p)
    (hR : ∀ y ∈ B, (R y).card=k-1 ∧ cone p (q*N) v y (R y)) (s : ℝ) :
    q^3*N^3*(∑ j ∈ range p, wedges B R (grid N p v s) j) ≤
      (2*q+1)^3*p*B.card*(k-1)*(k-2) := by
  let E := grid N p v s
  have hc (y) (hy : y ∈ B) :
      q^3*N^3*third p (hits (R y) E) (hits {y} E) ≤ (2*q+1)^3*p*(k-1)*(k-2) := by
    obtain ⟨hr,hc⟩ := hR y hy
    rw [mixed_count _ _ _ (grid_sub N p v s),mixedTriples,mul_sum]
    calc
      _ ≤ ∑ _i ∈ R y, (2*q+1)^3*p*(k-2) := by
        apply sum_le_sum
        intro i hi
        rw [mul_sum]
        calc
          _ ≤ ∑ _j ∈ (R y).erase i, (2*q+1)^3*p := by
            apply sum_le_sum
            intro j hj
            rw [sum_singleton]
            exact wedge_upper hN hq hp s (hc i hi j hj)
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

end GB18.ForestBands
