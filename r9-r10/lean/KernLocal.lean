import KernEscape
import KernRank
noncomputable section
namespace GB18.Wide
open GB18.Incidence Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


def exceptions (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  triples U (fun i k l => miss
    (localRankOne p (19*N) (v i) (v k) (v l) ∧ free3 p (bandwidth N) (v i) (v k) (v l)))

def shortCount (N p : ℕ) (v : I → ℕ) (U : Finset I) :=
  triples U (fun i k l => miss (free3 p (bandwidth N) (v i) (v k) (v l)))

theorem blocked_le_exceptions (hN : 20≤N) (hp : (20*N)^2≤p) (v : I → ℕ) (U : Finset I) :
    blocked N p v U ≤ exceptions N p v U := by
  unfold blocked exceptions triples
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro l _
  dsimp only
  by_cases he : localRankOne p (19*N) (v i) (v k) (v l) ∧ free3 p (bandwidth N) (v i) (v k) (v l)
  · have hc : cleared p N (v i) (v k) (v l) :=
      local_quiet hN hp (by unfold bandwidth;omega) he.1 he.2
    unfold miss
    rw [ite_eq_left hc,ite_eq_left he]
  unfold miss
  rw [ite_eq_right he]
  split <;> norm_num

theorem count_eq (hl : ∀ i ∈ U, ∀ k ∈ U.erase i, ∀ l ∈ (U.erase i).erase k,
    localRankOne p (19*N) (v i) (v k) (v l)) :
    exceptions N p v U = shortCount N p v U := by
  unfold exceptions shortCount triples
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hℓ
  simp only [hl i hi k hk l hℓ,true_and]

variable {w : Fin (N-1) → ℕ}

theorem local_lift (hN : 20≤N) (hp : p.Prime) (hw : ∀ i, 0<w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card=2*N/5)
    (hf : ∀ i ∈ units p w, ∀ k ∈ (units p w).erase i, free2 p (20*N) (w i) (w k))
    (hx : 5*exceptions N p w (units p w) ≤ 2*((units p w).card:ℝ)^2) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) := by
  have hc : 3 ≤ (units p w).card := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ w i)
    rw [hm,card_univ,Fintype.card_fin] at h
    unfold units
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(units p w).card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<((units p w).erase i).card by rw [card_erase_of_mem hi];omega)
  have hp' := square_pack hp.pos (hf i hi k hk)
  exact wide_lift hN hp hw hm hf
    ((mul_le_mul_of_nonneg_left (blocked_le_exceptions hN hp' w (units p w)) (by norm_num)).trans hx)

end GB18.Wide
