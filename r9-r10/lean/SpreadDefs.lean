import EchoPerm
import FibreCriterion
noncomputable section
namespace GB18.Incidence
open Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


/-- Value one if the indicated test fails. -/
def miss (t : Prop) : ℝ := if t then 0 else 1

theorem miss_nonneg (t : Prop) : 0 ≤ miss t := by unfold miss; split <;> norm_num

def anyPair (p M u w z : ℕ) : Prop :=
  free2 p M u w ∨ free2 p M w z ∨ free2 p M z u

def pairCount (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  ∑ i ∈ U, ∑ k ∈ U.erase i, miss (free2 p (20*N) (v i) (v k))

def tripleCount (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  triples U (fun i k l => miss (free3 p (20*N) (v i) (v k) (v l)))

def cliqueCount (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  triples U (fun i k l => miss (anyPair p (20*N) (v i) (v k) (v l)))

def meetsBudget (N p : ℕ) (v : I → ℕ) (U : Finset I) : Prop :=
  26*pairCount N p v U + 2*tripleCount N p v U + N*cliqueCount N p v U ≤ 4*(U.card:ℝ)^2

theorem pair_nonneg (N p : ℕ) (v : I → ℕ) (U : Finset I) :
    0 ≤ pairCount N p v U :=
  sum_nonneg (fun i _ => sum_nonneg (fun k _ => miss_nonneg _))

theorem budget_prime (hm : 3≤U.card) (hp : 0<p) (hb : meetsBudget N p v U) :
    (20*N)^2≤p := by
  by_contra h
  have hfree (i k : I) : ¬free2 p (20*N) (v i) (v k) := fun he => h (square_pack hp he)
  have ha : pairCount N p v U = (U.card:ℝ)*(U.card-1)*1 := by
    unfold pairCount
    rw [← pairs_const U hm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    exact ite_eq_right (hfree i k)
  have hd : 0 ≤ tripleCount N p v U :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => miss_nonneg _)))
  have hc : 0 ≤ cliqueCount N p v U :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => miss_nonneg _)))
  have hm' : (3:ℝ)≤U.card := by exact_mod_cast hm
  unfold meetsBudget at hb
  rw [ha] at hb
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hc]

theorem no_pairs_budget (hf : ∀ i ∈ U, ∀ k ∈ U.erase i, free2 p (20*N) (v i) (v k))
    (hd : tripleCount N p v U ≤ 2*(U.card:ℝ)^2) : meetsBudget N p v U := by
  have ha : pairCount N p v U=0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun k hk => ite_eq_left (hf i hi k hk)))
  have hc : cliqueCount N p v U=0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro l _
    have hx : anyPair p (20*N) (v i) (v k) (v l) := Or.inl (hf i hi k hk)
    exact ite_eq_left hx
  unfold meetsBudget
  rw [ha,hc]
  linarith

end GB18.Incidence
