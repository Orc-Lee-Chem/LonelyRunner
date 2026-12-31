import FibreGrid
noncomputable section
namespace GB18.Harmonic
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 2100000
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} 


variable {E : I → Finset ℕ}

def hit (E : I → Finset ℕ) (j : ℕ) (i : I) : ℝ := if j ∈ E i then 1 else 0

theorem centered (U : Finset I) (E : I → Finset ℕ) (j : ℕ)
    (hc : ∃ i ∈ U, j ∈ E i) :
    14*(∑ i ∈ U, ∑ k ∈ U.erase i, hit E j i * hit E j k) ≤
      64*((∑ i ∈ U, hit E j i)-1) +
      ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k,
        hit E j i * hit E j k * hit E j l := by
  let e := hit E j
  let r := ∑ i ∈ U, e i
  have he (i : I) : e i*e i=e i := by by_cases hh : j ∈ E i <;> simp [e,hit,hh]
  have hr : 1≤r := by
    obtain ⟨i,hi,hj⟩ := hc
    have h := single_le_sum (f:=e) (fun i _ => by by_cases hh : j ∈ E i <;> simp [e,hit,hh]) hi
    simpa [e,hit,hj,r] using h
  have hp (i : I) (hi : i ∈ U) :
      ∑ k ∈ U.erase i, e i * e k = e i*(r-1) := by
    have h : r = e i + ∑ k ∈ U.erase i, e k := (add_sum_erase U e hi).symm
    rw [← mul_sum,h]
    linarith only [he i]
  have ht (i : I) (hi : i ∈ U) (k : I) (hk : k ∈ U.erase i) :
      ∑ l ∈ (U.erase i).erase k, e i * e k * e l = e i * e k * (r-2) := by
    have h : r = e i + (e k + ∑ l ∈ (U.erase i).erase k, e l) := by
      rw [add_sum_erase _ _ hk,add_sum_erase _ _ hi]
    rw [← mul_sum,h]
    linarith only [congrArg (· * e k) (he i),congrArg (· * e i) (he k)]
  have h₂ : (∑ i ∈ U, ∑ k ∈ U.erase i, e i * e k) = r*(r-1) := by
    rw [sum_congr (s₂:=U) rfl hp,← sum_mul]
  have h₃ : (∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k, e i * e k * e l)
      = r*(r-1)*(r-2) := by
    rw [← h₂,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    exact sum_congr rfl (ht i hi)
  change 14*(∑ i ∈ U, ∑ k ∈ U.erase i, e i * e k) ≤ 64*(r-1) +
    ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k, e i * e k * e l
  rw [h₂,h₃]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (r-8))]

theorem ordered_moment (hs : ∀ i ∈ U, E i ⊆ range p)
    (hc : ∀ j ∈ range p, ∃ i ∈ U, j ∈ E i) :
    14*(∑ i ∈ U, ∑ k ∈ U.erase i, ((E i ∩ E k).card:ℝ)) ≤
      64*((∑ i ∈ U, ((E i).card:ℝ))-p) +
      ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k,
        ((E i ∩ E k ∩ E l).card:ℝ) := by
  have h₁ : (∑ j ∈ range p, ∑ i ∈ U, hit E j i) = ∑ i ∈ U, ((E i).card:ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simpa [hit] using sum_inter _ (hs i hi) 1
  have h₂ : (∑ j ∈ range p, ∑ i ∈ U, ∑ k ∈ U.erase i, hit E j i * hit E j k) =
      ∑ i ∈ U, ∑ k ∈ U.erase i, ((E i ∩ E k).card:ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    have ht : E i ∩ E k ⊆ range p := fun _ hj => hs i hi (mem_inter.mp hj).1
    rw [← mul_one ((E i ∩ E k).card:ℝ),← sum_inter _ ht]
    apply sum_congr rfl
    intro j _
    by_cases hi' : j ∈ E i <;> by_cases hk' : j ∈ E k <;> simp [hit,hi',hk']
  have h₃ : (∑ j ∈ range p, ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k,
        hit E j i * hit E j k * hit E j l) =
      ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k,
        ((E i ∩ E k ∩ E l).card:ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    have ht : E i ∩ E k ∩ E l ⊆ range p := by
      intro j hj
      exact hs i hi (mem_inter.mp (mem_inter.mp hj).1).1
    rw [← mul_one ((E i ∩ E k ∩ E l).card:ℝ),← sum_inter _ ht]
    apply sum_congr rfl
    intro j _
    by_cases hi' : j ∈ E i <;> by_cases hk' : j ∈ E k <;>
      by_cases hl' : j ∈ E l <;> simp [hit,hi',hk',hl']
  have h := sum_le_sum (s:=range p) (fun j hj => centered U E j (hc j hj))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, h₁,h₂,h₃] at h
  simpa using h

end GB18.Harmonic
