import VerticalGain

/-! Integral single-speed ceilings, pair floors and an exact defect budget.
The side sizes may be arbitrary. Assumptions on the smaller side are
used only to compress this budget, after the local counting argument. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1100000

def singleMax (N p : ℕ) := (2*p+N)/N
def pairMin (N p : ℕ) := (2432079*p + 640000*N^2-1)/(640000*N^2)

variable {N p : ℕ} {ι : Type} {s : ℝ}

theorem singleMax_hits (hN : 20 ≤ N) (hp : p.Prime)
    {v : ι → ℕ} (A : Finset ι) (ha : ∀ i ∈ A, ¬p ∣ v i) (s : ℝ) :
    (∑ j ∈ range p, hits A (grid N p v s) j) ≤ A.card*singleMax N p := by
  classical
  rw [total_hits A _ (grid_sub N p v s)]
  calc
    _ ≤ ∑ _i ∈ A, singleMax N p := by
      apply sum_le_sum
      intro i hi
      have ht := grid_first hN hp s ({i} : Finset ι) (v:=v) (by simpa using ha i hi)
      rw [total_hits _ _ (grid_sub N p v s),sum_singleton,card_singleton,one_mul] at ht
      exact (Nat.le_div_iff_mul_le (by omega : 0<N)).mpr (by rw [mul_comm];exact ht)
    _ = _ := by simp

theorem pairMin_le {y : ℕ} (hN : 20 ≤ N) (h : 2432079*p ≤ 640000*N^2*y) :
    pairMin N p ≤ y := by
  unfold pairMin
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity)]
  rw [Nat.succ_mul y,mul_comm y]
  have hp : 0 < 640000*N^2 := by positivity
  omega

theorem pairMin_hits (hN : 20 ≤ N) (hp : 0 < p)
    {v : ι → ℕ} {A B : Finset ι} (h : ∀ i ∈ A, ∀ k ∈ B, free2 p (20*N) (v i) (v k)) (s : ℝ) :
    A.card*B.card*pairMin N p ≤
      ∑ j ∈ range p, hits A (grid N p v s) j * hits B (grid N p v s) j := by
  rw [cross_hits A B _ (grid_sub N p v s)]
  calc
    _ = ∑ _i ∈ A, ∑ _k ∈ B, pairMin N p := by simp;ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact sum_le_sum (fun k hk => pairMin_le hN (improved_floor hN hp s (v i) (v k) (h i hi k hk)))

variable {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

theorem vertical_integral (hN : 20 ≤ N) (hp : p.Prime)
    (hU : A ∪ B = units p v) (hz : safePhase N p v s)
    (h : separated p v A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    2*(A.card*B.card*pairMin N p)+3*p ≤
      3*((A.card+B.card)*singleMax N p)+defect A.card B.card*H.card ∧
    H ⊆ six p (hits A E) (hits B E) := by
  have hc := shift_cover hp.pos hz hU hf
  refine ⟨?_,heavy_subset hc⟩
  have ht := sum_cap (fun j _ => hits_le A _ j) (fun j _ => hits_le B _ j) hc
  have hu : ∀ i ∈ A ∪ B, ¬p ∣ v i := by
    rw [hU]
    exact fun _ hi => (mem_filter.mp hi).2
  have h₁ := singleMax_hits hN hp A (fun i hi => hu i (mem_union_left _ hi)) s
  have h₂ := singleMax_hits hN hp B (fun i hi => hu i (mem_union_right _ hi)) s
  have h₃ := pairMin_hits hN hp.pos h s
  rw [sum_add_distrib] at ht
  linarith only [h₁,h₂,h₃,ht]

theorem defect_eq_full {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    defect a b + 3*(a+b) = 2*a*b+3 := by
  apply Nat.sub_add_cancel
  linarith only [Nat.mul_le_mul_left a hb,Nat.mul_le_mul_right b ha]

theorem product_floor {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    r*(a+b-r) ≤ a*b := by
  have h : r*(a+b-r)+r*r = r*(a+b) := by
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  nlinarith

theorem integral_compress {a b r p H F C L : ℕ} (hr : 3 ≤ r) (ha : r ≤ a) (hb : r ≤ b)
    (hL : L ≤ F) (hH : H ≤ L)
    (ht : 2*(a*b*F)+3*p ≤ 3*((a+b)*C)+defect a b*H) :
    2*(r*(a+b-r))*F+3*p+3*(a+b)*L ≤
      3*(a+b)*C+(2*(r*(a+b-r))+3)*L := by
  have hh := product_floor ha hb
  have hc : a*b*L + r*(a+b-r)*F ≤ a*b*F + r*(a+b-r)*L := by nlinarith only [hh,hL]
  linarith only [ht,hc,Nat.mul_le_mul_left (defect a b) hH,
    congrArg (fun t => t*L) (defect_eq_full (hr.trans ha) (hr.trans hb))]

def gainTest (N m r p L : ℕ) :=
  L ≤ pairMin N p ∧
    3*m*singleMax N p+(2*(r*(m-r))+3)*L < 2*(r*(m-r))*pairMin N p+3*p+3*m*L

theorem vertical_test (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    {r L : ℕ} (hr : 3 ≤ r) (ha : r ≤ A.card) (hb : r ≤ B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v)
    (ht : gainTest N (N-1-2*N/5) r p L) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    L < H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  obtain ⟨hh,hsub⟩ := vertical_integral hN hp hU hz h hf
  have hm' := (unit_cut_totals hN hp hm hU hd s).1
  rw [← hm'] at ht
  refine ⟨?_,hsub⟩
  by_contra! hn
  exact ht.2.not_ge (integral_compress hr ha hb ht.1 hn hh)

end GB18.Multi
