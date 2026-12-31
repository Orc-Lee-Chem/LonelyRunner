import KernCap
import SpreadSums
noncomputable section
namespace GB18.Wide
open GB18.Incidence Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


def cleared (p N u v w : ℕ) : Prop :=
  quiet p (19*N) (bandwidth N) u v w ∨ quiet p (19*N) (bandwidth N) v w u ∨
  quiet p (19*N) (bandwidth N) w u v

def blocked (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  triples U (fun i k l => miss (cleared p N (v i) (v k) (v l)))

theorem triple_limit {u v w : ℕ} (hN : 20≤N) (hp : 0<p) (s : ℝ)
    (hf : free2 p (20*N) u v) (hg : free2 p (20*N) v w) (hh : free2 p (20*N) w u) :
    200*(N:ℝ)^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤
      (p:ℝ)*(5000+850*N*miss (cleared p N u v w)) := by
  unfold miss
  split
  · rename_i h
    rw [mul_zero,add_zero,mul_comm (p:ℝ)]
    rcases h with h|h|h
    · exact wide_cap hN hp s hf h
    · simpa only [inter_assoc,inter_comm,inter_left_comm] using wide_cap hN hp s hg h
    · simpa only [inter_assoc,inter_comm,inter_left_comm] using wide_cap hN hp s hh h
  have ht := one_pair_limit hN hp s hf w
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N),
    show (0:ℝ)≤p by positivity,show 0≤(p:ℝ)*N by positivity]

theorem triple_total (hN : 20≤N) (hm : 3≤U.card) (hp : 0<p)
    (hf : ∀ i ∈ U, ∀ k ∈ U.erase i, free2 p (20*N) (v i) (v k)) (s : ℝ) :
    200*(N:ℝ)^3*triples U (fun i k l =>
      ((arc N p s (v i) ∩ arc N p s (v k) ∩ arc N p s (v l)).card:ℝ)) ≤
      (p:ℝ)*(5000*(U.card:ℝ)*(U.card-1)*(U.card-2)+850*N*blocked N p v U) := by
  have h := sum_le_sum (s:=U) (fun i hi =>
    sum_le_sum (s:=U.erase i) (fun k hk =>
      sum_le_sum (s:=(U.erase i).erase k) (fun l hl =>
        triple_limit hN hp s (hf i hi k hk)
          (hf k (mem_erase.mp hk).2 l (mem_erase.mpr
            ⟨(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).2⟩))
          (hf l (mem_erase.mp (mem_erase.mp hl).2).2 i
            (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hl).2).1.symm,hi⟩)))))
  simp only [← mul_sum,sum_add_distrib] at h
  have ht := triples_const U hm 5000
  unfold triples at ht
  rw [ht] at h
  unfold blocked triples
  linarith only [h]

end GB18.Wide
