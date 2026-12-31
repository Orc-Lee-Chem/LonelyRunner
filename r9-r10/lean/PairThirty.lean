import SingletonFifty

namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}

theorem thirty_outside (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (he : free3 p 30 u v w) :
    2*p ≤ 675*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have h : ArcMesh 30 3 20 := ⟨by decide,by decide,by decide,by norm_num⟩
  have ht := sum_le_sum (s:=range p) (fun j hj => outside_point h (by decide) s u v w j hj)
  have hh : (arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w ⊆ range p :=
    fun _ hj => (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hj).1).1).1
  rw [sum_inter _ hh,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    product_three hp (by decide) he (below_mean h p s u) (below_mean h p s v)
      (mask_mean h.hm 3 20 p s w),
    product_three hp (by decide) he (corrected_mean h p s u) (corrected_mean h p s v)
      (mask_mean h.hm 3 20 p s w),
    product_three hp (by decide) he (upper_mean h.hm 3 20 p s u) (upper_mean h.hm 3 20 p s v)
      (loss_mean h.hm 3 20 p s w)] at ht
  have hg : 2*(p:ℝ) ≤ 675*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
    push_cast at ht
    linarith only [ht]
  exact_mod_cast hg

variable {v : Fin 19 → ℕ} {a b z : Fin 19}

theorem lone_column_thirty (hz : loneColumn p v z)
    (ha : a ∈ (units (N:=20) p v).erase z) (hb : b ∈ (units (N:=20) p v).erase z)
    (hne : a ≠ b) (hf : free2 p 30 (v a) (v b)) :
    free3 p 30 (v a) (v b) (v z) := by
  intro x y w hx hy hw he
  have hw' : w = 0 := by
    by_contra hn
    have hh : ({a,b} : Finset (Fin 19)) ⊆ (units (N:=20) p v).erase z :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    have hw' : |w| < (400:ℕ) := by omega
    apply hz.2 _ hh (by simp [hne]) w hn hw' (fun j => if j=a then x else y)
    · intro j _
      split <;> omega
    · simpa [hne,Ne.symm hne,add_comm,add_assoc,add_left_comm] using he
  rw [hw',zero_mul,add_zero] at he
  exact ⟨(hf _ _ hx hy he).1,(hf _ _ hx hy he).2,hw'⟩

end GB18.Multi
