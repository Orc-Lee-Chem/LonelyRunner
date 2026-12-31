import SpreadDefs
import EchoLow
noncomputable section
namespace GB18.Incidence
open Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}

open PrimeBlockTools
variable {u w z : ℕ}

theorem full_grid (hN : 20≤N) : ArcMesh (20*N) 40 N := by
  refine ⟨by omega,by decide,by omega,?_⟩
  push_cast
  ring

theorem single_limit (hN : 20≤N) (hp : p.Prime) (hu : ¬p ∣ u) (s : ℝ) :
    (N:ℝ)*(arc N p s u).card ≤ 2*p+N := by
  have hnr : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hh : 1/(N:ℝ)<1/2 := by rw [div_lt_div_iff₀ hn (by norm_num)]; linarith
  have h := (eligibleGrid_card_bounds u p (hp.coprime_iff_not_dvd.mpr hu).symm
    hp.pos (div_nonneg zero_le_one hn.le) hh s).2
  have h' := mul_le_mul_of_nonneg_left h hn.le
  rw [show (N:ℝ)*(2*p*(1/(N:ℝ))+1)=2*p+N by field_simp] at h'
  exact h'

theorem pair_min (hN : 20≤N) (hp : 0<p) (s : ℝ) (u w : ℕ) :
    760*(p:ℝ)*(1-miss (free2 p (20*N) u w)) ≤
      200*(N:ℝ)^2*(arc N p s u ∩ arc N p s w).card := by
  unfold miss
  split
  · rename_i h
    have he := grid_pair_bound (full_grid hN) hp s u w h
    push_cast at he
    linarith only [he]
  simp only [sub_self,mul_zero]
  positivity

theorem one_pair_limit (hN : 20≤N) (hp : 0<p) (s : ℝ)
    (he : free2 p (20*N) u w) (z : ℕ) :
    400*(N:ℝ)^2*(arc N p s u ∩ arc N p s w ∩ arc N p s z).card ≤ 1681*(p:ℝ) := by
  have hq : quiet p (20*N) 1 u w z := by
    intro a b c _ _ hc _
    rw [abs_lt] at hc
    omega
  have h := quiet_cap (full_grid hN) hp s u w z he hq (by norm_num : (0:ℝ) ≤ 1)
    (fun j hj => (low_on_arc hN hj).1.ge)
  push_cast at h
  linarith only [h]

theorem triple_max (hN : 20≤N) (hp : p.Prime) (hp' : (20*N)^2≤p)
    (hu : ¬p ∣ u) (s : ℝ) (w z : ℕ) :
    200*(N:ℝ)^3*(arc N p s u ∩ arc N p s w ∩ arc N p s z).card ≤
      (p:ℝ)*(1800+850*N*miss (free3 p (20*N) u w z)+425*(N:ℝ)^2*miss (anyPair p (20*N) u w z)) := by
  let T := arc N p s u ∩ arc N p s w ∩ arc N p s z
  have hn : (20:ℝ)≤N := by exact_mod_cast hN
  have ha := miss_nonneg (free3 p (20*N) u w z)
  have hb := miss_nonneg (anyPair p (20*N) u w z)
  have h₁ := mul_nonneg (show 0≤(p:ℝ)*N by positivity) ha
  have h₂ := mul_nonneg (show 0≤(p:ℝ)*(N:ℝ)^2 by positivity) hb
  by_cases h : free3 p (20*N) u w z
  · have ht := grid_triple_bound (full_grid hN) hp.pos s u w z h
    push_cast at ht
    linarith only [ht,h₁,h₂,show (0:ℝ)≤p by positivity]
  have hd : miss (free3 p (20*N) u w z)=1 := ite_eq_right h
  by_cases he : anyPair p (20*N) u w z
  · have ht : 400*(N:ℝ)^2*T.card ≤ 1681*(p:ℝ) := by
      unfold T
      rcases he with h|h|h
      · exact one_pair_limit hN hp.pos s h z
      · simpa only [inter_assoc,inter_comm,inter_left_comm] using one_pair_limit hN hp.pos s h u
      · simpa only [inter_assoc,inter_comm,inter_left_comm] using one_pair_limit hN hp.pos s h w
    unfold T at ht
    rw [hd]
    linarith only [h₂,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N),
      show (0:ℝ)≤p by positivity,show 0≤(p:ℝ)*N by positivity]
  have hc : miss (anyPair p (20*N) u w z)=1 := ite_eq_right he
  have hsub : T ⊆ arc N p s u := fun _ hj => (mem_inter.mp (mem_inter.mp hj).1).1
  have hc' : (T.card:ℝ) ≤ (arc N p s u).card := by exact_mod_cast card_le_card hsub
  have ht := (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg N)).trans (single_limit hN hp hu s)
  have hp₀ : 8*(N:ℝ) ≤ p := by exact_mod_cast (show 8*N ≤ p by nlinarith)
  unfold T at ht
  rw [hc]
  linarith only [h₁,mul_le_mul_of_nonneg_left ht (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left hp₀ (sq_nonneg (N:ℝ)),show (0:ℝ)≤p by positivity]

end GB18.Incidence
