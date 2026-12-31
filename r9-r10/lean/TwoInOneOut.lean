import EndpointFloor

/-! Signed quadrature for two closed arcs and the complement of a third. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 850000

variable {N M K p : ℕ}

theorem outside_point (h : ArcMesh M K N) (hk : 2 ≤ K)
    (s : ℝ) (u v w j : ℕ) (hj : j ∈ range p) :
    let F := below M K N p s
    let B := corrected M K N p s
    let P := upper M K N p s
    let T := mask M K N p s w j
    let R := loss M K N p s w j
    4*(F u j * F v j * T) - B u j * B v j * T - 4*(P u j * P v j * R) ≤
      if j ∈ (arc N p s u ∩ arc N p s v) \ arc N p s w then 4*(M:ℝ)^4 else 0 := by
  let P := upper M K N p s
  let T := mask M K N p s w j
  let R := loss M K N p s w j
  have ht : 0 ≤ T := (mask_bounds h _ _ _ _).1
  have hr : 0 ≤ R := loss_nonneg ..
  have he := mul_le_mul_of_nonneg_right (corrected_point h hk s u v j hj) ht
  have hg : 0 ≤ P u j * P v j * R :=
    mul_nonneg (mul_nonneg (upper_nonneg ..) (upper_nonneg ..)) hr
  dsimp only
  by_cases hxy : j ∈ arc N p s u ∩ arc N p s v
  · rw [ite_eq_left hxy] at he
    by_cases hz : j ∈ arc N p s w
    · have hl := mul_le_mul_of_nonneg_left (show T ≤ R from mask_hit h hz)
        (show (0:ℝ) ≤ M^4 by positivity)
      have hu : (M:ℝ)^4 ≤ P u j * P v j := by
        rw [show (M:ℝ)^4=M^2*M^2 by ring]
        exact mul_le_mul (arc_lower h (mem_inter.mp hxy).1) (arc_lower h (mem_inter.mp hxy).2)
          (sq_nonneg _) (upper_nonneg ..)
      rw [ite_eq_right (fun h => (mem_sdiff.mp h).2 hz)]
      unfold P at hu
      unfold T at he hl
      unfold R at hl
      linarith only [he,hl,mul_le_mul_of_nonneg_right hu (loss_nonneg M K N p s w j)]
    · rw [ite_eq_left (mem_sdiff.mpr ⟨hxy,hz⟩)]
      have hl := mul_le_mul_of_nonneg_left (mask_bounds h p s w j).2
        (show (0:ℝ) ≤ M^4 by positivity)
      unfold T at he
      unfold P R at hg
      linarith only [he,hl,hg]
  · rw [ite_eq_right hxy] at he
    rw [ite_eq_right (fun h => hxy (mem_sdiff.mp h).1)]
    unfold T at he
    unfold P R at hg
    linarith only [he,hg]

theorem fifty_outside (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (he : free3 p 50 u v w) :
    819*p ≤ 156250*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have h : ArcMesh 50 5 20 := ⟨by decide,by decide,by decide,by norm_num⟩
  have ht := sum_le_sum (s:=range p) (fun j hj => outside_point h (by decide) s u v w j hj)
  have hh : (arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w ⊆ range p :=
    fun _ hj => (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hj).1).1).1
  rw [sum_inter _ hh,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    product_three hp (by decide) he (below_mean h p s u) (below_mean h p s v)
      (mask_mean h.hm 5 20 p s w),
    product_three hp (by decide) he (corrected_mean h p s u) (corrected_mean h p s v)
      (mask_mean h.hm 5 20 p s w),
    product_three hp (by decide) he (upper_mean h.hm 5 20 p s u) (upper_mean h.hm 5 20 p s v)
      (loss_mean h.hm 5 20 p s w)] at ht
  have hg : 819*(p:ℝ) ≤ 156250*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
    push_cast at ht
    linarith only [ht]
  exact_mod_cast hg

end GB18.Mesh
