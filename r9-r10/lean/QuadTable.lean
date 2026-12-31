import QuadCore

/-! Compact, independently checked integer parameter table.
Every entry is (N, smallest side allowed, sufficient nullity). -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend
open scoped Classical
set_option maxHeartbeats 850000

def shortTable : List (ℕ × ℕ × ℕ) :=
  [(20,2,3),(21,2,3),(22,3,4),(23,2,3),(24,3,4),
   (25,2,3),(26,3,4),(27,5,6),(28,3,4),(29,5,6),
   (30,3,4),(31,5,6),(32,6,7),(33,5,6),(34,6,7),
   (35,5,6),(36,6,7),(37,8,9),(38,6,7),(39,8,9),
   (40,6,7),(41,8,9),(43,8,9),(45,8,9),(46,13,18),
   (48,12,14),(50,12,14)]

theorem short_table_test {N k d : ℕ} (h : (N,k,d) ∈ shortTable) :
    let m := N-1-2*N/5
    20 ≤ N ∧ 0 < k ∧ k < d ∧ k ≤ (m+2-2*k)*(d-k) ∧ admissible N m (k*(m-k)) := by
  simp only [shortTable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    unfold admissible <;> decide

theorem short_table_core {N k d p : ℕ} {v : Fin (N-1) → ℕ}
    (h : (N,k,d) ∈ shortTable) (hp : p.Prime) (hp' : 20*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : d ≤ sparseCorank p (20*N) 3 v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨hN,hk,hl,hg,hc⟩ := short_table_test h
  have hu := units_card hN hm
  apply quad_corank_core hN hp hp' hv hm hk (hl.trans_le hd)
  · rw [hu]
    exact hg.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hd k))
  · rwa [hu]

end GB18.Multi

