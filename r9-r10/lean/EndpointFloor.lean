import EndpointMean
import FibreCriterion

/-! A strict improvement of 19/(5N²), under the very same bounded pair test. -/
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 850000

variable {N M K p : ℕ}

theorem corrected_point (h : ArcMesh M K N) (hk : 2 ≤ K)
    (s : ℝ) (u v j : ℕ) (hj : j ∈ range p) :
    let F := below M K N p s
    let B := corrected M K N p s
    4*(F u j * F v j) - B u j*B v j ≤
      if j ∈ arc N p s u ∩ arc N p s v then 4*(M:ℝ)^4 else 0 := by
  let F := below M K N p s
  let B := corrected M K N p s
  let I := fun a => if j ∈ arc N p s a then (M:ℝ)^2 else 0
  have hh (a) : F a j ≤ I a := by
    unfold I
    split
    · exact arc_error h s a j
    · exact sub_nonpos.mpr (arc_off h hj ‹_›)
  have hl (a) : -B a j ≤ 2*F a j := corrected_below h.hk _ _ _ _ _ _
  have hi (a) : 0 ≤ I a := by unfold I; split <;> positivity
  have he := signed_product (corrected_nonneg hk N M p s u j) (corrected_nonneg hk N M p s v j)
    (hi u) (hi v) (hl u) (hl v) (hh u) (hh v)
  have hx : (if j ∈ arc N p s u ∩ arc N p s v then 4*(M:ℝ)^4 else 0) = 4*I u*I v := by
    by_cases h₁ : j ∈ arc N p s u <;> by_cases h₂ : j ∈ arc N p s v <;>
      simp [I,h₁,h₂]
    ring
  dsimp only
  rw [hx,← mul_assoc]
  exact he

theorem corrected_pair_bound (h : ArcMesh M K N) (hk : 2 ≤ K)
    (hp : 0 < p) (s : ℝ) (u v : ℕ) (he : free2 p M u v) :
    (((K:ℝ)-1)^2-(1-1/(K:ℝ))^2)*p ≤
      (M:ℝ)^2*(arc N p s u ∩ arc N p s v).card := by
  have ht := sum_le_sum (s:=range p) (fun j hj => corrected_point h hk s u v j hj)
  have hm : 0 < M := lt_of_lt_of_le (by decide) h.hm
  have hh : arc N p s u ∩ arc N p s v ⊆ range p :=
    fun _ hj => (mem_filter.mp (mem_inter.mp hj).1).1
  rw [sum_inter _ hh,sum_sub_distrib,← mul_sum,
    product_two hp hm he (below_mean h p s u) (below_mean h p s v),
    product_two hp hm he (corrected_mean h p s u) (corrected_mean h p s v)] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M^2 by positivity)
  linarith only [ht]

theorem improved_floor (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (u v : ℕ)
    (h : free2 p (20*N) u v) :
    2432079*p ≤ 640000*N^2*(arc N p s u ∩ arc N p s v).card := by
  have hmesh : ArcMesh (20*N) 40 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have ht := corrected_pair_bound hmesh (by decide) hp s u v h
  push_cast at ht
  have hg : 2432079*(p:ℝ) ≤ 640000*N^2*(arc N p s u ∩ arc N p s v).card := by
    linarith only [ht]
  exact_mod_cast hg

end GB18.Mesh

