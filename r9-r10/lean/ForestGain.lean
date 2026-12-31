import ProductBound

/-! A lower bound on the total mask using any oriented forest of free pairs. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {N M K p : ℕ} {v : ι → ℕ} {A S : Finset ι}
    {u : ι → ι} {d : ι → ℕ}

def deduction (S : Finset ι) (u : ι → ι) (F : ι → ℝ) (i : ι) :=
  if i ∈ S then (1-F i)*(1-F (u i)) else 0

theorem forest_point (F : ι → ℝ) (hh : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (ht : ∀ i ∈ A, i ∈ S → u i ∈ A ∧ d (u i) < d i) :
    1-(∏ i ∈ A, F i) ≤ (∑ i ∈ A, (1-F i)) - ∑ i ∈ A, deduction S u F i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image A d hn
      let B := A.erase i
      have hb : ∀ k ∈ B, k ∈ S → u k ∈ B ∧ d (u k) < d k := by
        intro k hk hs
        have hka := (mem_erase.mp hk).2
        obtain ⟨hu,hd⟩ := ht k hka hs
        have hne : u k ≠ i := by
          intro h
          rw [h] at hd
          exact (hmax _ hka).not_gt hd
        exact ⟨mem_erase.mpr ⟨hne,hu⟩,hd⟩
      have he := ih B (erase_ssubset hi) hb
      have hg : (1-F i)*(∏ k ∈ B, F k) ≤ (1-F i)-deduction S u F i := by
        unfold deduction
        split
        · rename_i hsi
          obtain ⟨hu,hd⟩ := ht i hi hsi
          have hne : u i ≠ i := by intro h; rw [h] at hd; omega
          have hx := prod_hit (A:=B) hh (mem_erase.mpr ⟨hne,hu⟩)
          linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (hh i).2)]
        · rw [sub_zero]
          exact mul_le_of_le_one_right (sub_nonneg.mpr (hh i).2) (prod_bounds hh B).2.1
      rw [← mul_prod_erase A F hi,← add_sum_erase A _ hi,← add_sum_erase A _ hi]
      unfold B at hg he
      linarith only [hg,he]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp

theorem forest_total (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (hm : M ≤ p)
    (ha : ∀ i ∈ A, (v i).Coprime p)
    (hs : S ⊆ A) (ht : ∀ i ∈ S, u i ∈ A ∧ d (u i) < d i ∧ free2 p M (v i) (v (u i))) :
    p*(1-A.card*((K:ℝ)/M)+S.card*((K:ℝ)/M)^2) ≤ ∑ j ∈ range p, weight M K N p s v A j := by
  let F := fun i => mask M K N p s (v i)
  have he := sum_le_sum (s:=range p) (fun j _ =>
    forest_point (S:=S) (u:=u) (d:=d) (A:=A) (fun i => F i j)
      (fun i => mask_bounds h _ _ _ _)
      (fun i _ hi => ⟨(ht i hi).1,(ht i hi).2.1⟩))
  have hg (i : ι) : exactMean p M (v i) (fun j => 1-F i j) ((K:ℝ)/M) := by
    simpa only [sub_sub_cancel] using
      (exactMean.one p M (v i)).sub (mask_mean h.hm K N p s (v i))
  have hx : (∑ j ∈ range p, ∑ i ∈ A, (1-F i j)) = A.card*(p*(K/(M:ℝ))) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, p*(K/(M:ℝ)) :=
        sum_congr rfl fun i hi => (hg i).total (unit_free hp hm (ha i hi))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hy : (∑ j ∈ range p, ∑ i ∈ A, deduction S u (fun k => F k j) i) =
      S.card*(p*(K/(M:ℝ))*(K/(M:ℝ))) := by
    have hh : A.filter (fun i => i ∈ S) = S := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hi => hs hi)
    simp only [deduction,← sum_filter,hh]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ S, p*(K/(M:ℝ))*(K/(M:ℝ)) :=
        sum_congr rfl fun i hi => product_two hp (by have := h.hm; omega)
          (ht i hi).2.2 (hg i) (hg (u i))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [sum_sub_distrib,sum_sub_distrib,hx,hy,sum_const,card_range,nsmul_eq_mul] at he
  unfold weight
  unfold F at he
  linarith only [he]

end GB18.Blend

