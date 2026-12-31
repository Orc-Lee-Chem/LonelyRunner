import LinearBlend
import SixGrid

/-! Spectral obstruction using the linear budget. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh GB18.Multi PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000

variable {N p M K L R d : ℕ} {ι : Type} {v : ι → ℕ} {A B : Finset ι}
    {f : ℕ → ℝ} {β c r : ℝ}

theorem linear_total (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (hm : M ≤ p) (hu : ∀ i ∈ A, (v i).Coprime p)
    (hb : ∀ i ∈ B, sparseAway p M L d v A (v i))
    (hf : linearTest A.card d r c β f) (hr : r = B.card*((R+1:ℝ)/L))
    (hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B, j ∈ arc N p s (v i)) :
    (1-β)*(∑ j ∈ range p, weight M K N p s v A j) ≤
      p*(A.card/(M:ℝ)+c*A.card*((K:ℝ)/M)+r-β) := by
  let F := fun i => mask M K N p s (v i)
  let W := weight M K N p s v A
  let P := fun j => liftMask A (fun i => F i j) f
  let X := fun j => misses A (fun i => F i j)
  have he : ∀ j, W j ≤ P j ∧ r*P j ≤ β*W j+c*X j+r-β :=
    fun j => lift_budget (fun i => mask_bounds h p s (v i) j) hf
  have ha' : ∑ j ∈ range p, ∑ i ∈ A, loss M K N p s (v i) j = A.card*(p*(1/(M:ℝ))) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, p*(1/(M:ℝ)) :=
        sum_congr rfl (fun i hi => (loss_mean h.hm K N p s (v i)).total (unit_free hp hm (hu i hi)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hx : ∑ j ∈ range p, X j = A.card*(p*(K/(M:ℝ))) := by
    unfold X misses
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, p*(K/(M:ℝ)) := by
        apply sum_congr rfl
        intro i hi
        unfold F
        rw [sum_sub_distrib,(mask_mean h.hm K N p s (v i)).total (unit_free hp hm (hu i hi)),
          sum_const,card_range,nsmul_eq_mul]
        ring
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hb' : (∑ j ∈ range p, ∑ i ∈ B, W j * cap L R N p s (v i) j) ≤
      r*(∑ j ∈ range p, P j) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ B, (∑ j ∈ range p, P j)*((R+1:ℝ)/L) := by
        apply sum_le_sum
        intro i hi
        apply le_trans (sum_le_sum (s:=range p) (fun j _ =>
          mul_le_mul_of_nonneg_right (he j).1 (cap_nonneg L R N p s (v i) j)))
        exact le_of_eq (lift_average hp (lt_of_lt_of_le (by decide) h.hm) F _
          (fun k => mask_mean h.hm K N p s (v k)) (cap_mean g.hm R N p s (v i)) (hb i hi) hf.2.2)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hr]; ring
  have hci : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ ∅, j ∈ arc N p s (v i) := by simpa using hc
  have ht := sum_le_sum (s:=range p) (fun j hj => weight_point s h g j (hci j hj))
  simp only [sum_empty,add_zero,sum_add_distrib,ha'] at ht
  have h₀ := sum_le_sum (s:=range p) (fun j _ => (he j).2)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    hx,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at h₀
  change (1-β)*(∑ j ∈ range p, W j) ≤ _
  change (∑ j ∈ range p, W j) ≤ A.card*(p*(1/(M:ℝ))) +
    ∑ j ∈ range p, ∑ i ∈ B, W j * cap L R N p s (v i) j at ht
  simp only [div_eq_mul_inv] at ht h₀ ⊢
  linarith only [ht,hb',h₀]

end GB18.Blend

