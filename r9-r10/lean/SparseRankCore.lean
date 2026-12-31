import BernoulliCore
import SparseLabels
import UniformCore

/-! A rank criterion involving only rows of support O(sqrt N). -/
noncomputable section
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools Module
open scoped Classical
set_option maxHeartbeats 850000

variable {N p t : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

def sparseCorank (p M d : ℕ) (v : Fin (N-1) → ℕ) :=
  finrank ℚ (sparseLabels p M d v (units p v))

theorem cheb_corank_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hp' : 20*N ≤ p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (ht : 21*N/50 ≤ 2*t^2+1)
    (hd : (units p v).card - 21*N/50 < sparseCorank p (20*N) (2*t+1) v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let k := (units p v).card-21*N/50
  have hu := units_card hN hm
  have hh : k ≤ ((units p v).card+2-2*k)*(sparseCorank p (20*N) (2*t+1) v-k) := by
    have hg : k ≤ (units p v).card+2-2*k := by unfold k; omega
    exact hg.trans (Nat.le_mul_of_pos_right _ (by unfold k; omega))
  obtain ⟨A,B,hU,hAB,ha,hb,hf⟩ := sparse_dimension_cut (by unfold k; omega) hh hd
  unfold k at ha hb
  rw [← hU,card_union_of_disjoint hAB] at hu ha hb
  exact cheb_core (E:=∅) hN hp hv hp' hm (by simpa using hU) (by simp; omega)
    (by omega) (by omega) (by simp) (by omega) hf

theorem sparse_rank_obstruction (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hp' : 20*N ≤ p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (ht : 21*N/50 ≤ 2*t^2+1) (hf : ¬ lonely N v) :
    sparseCorank p (20*N) (2*t+1) v + 21*N/50 ≤ (units p v).card := by
  have hu := units_card hN hm
  by_contra! h
  exact hf (cheb_corank_core hN hp hv hp' hm ht (by omega))

end GB18.Multi

