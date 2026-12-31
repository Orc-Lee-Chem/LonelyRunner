import ProductMask

/-! Spectral support of block products. No independence inside the block. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 600000

variable {ι : Type} {v : ι → ℕ} {A : Finset ι} {p M L : ℕ} {t : ℤ}

def avoids (p M : ℕ) (v : ι → ℕ) (A : Finset ι) (t : ℤ) : Prop :=
  ∀ c : ι → ℤ, (∀ i ∈ A, |c i| < M) → ¬(p:ℤ) ∣ t+∑ i ∈ A, c i * v i

def away (p M L : ℕ) (v : ι → ℕ) (A : Finset ι) (u : ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → |b| < L → avoids p M v A (b*u)

theorem avoids.descend {i : ι} (hi : i ∉ A) (h : avoids p M v (insert i A) t)
    {a : ℤ} (ha : |a| < M) : avoids p M v A (t+a*v i) := by
  intro c hc hd
  let d := fun k => if k=i then a else c k
  have hh : ∀ k ∈ insert i A, |d k| < M := by
    intro k hk
    by_cases hki : k = i
    · simpa [d,hki] using ha
    · simpa [d,hki] using hc k ((mem_insert.mp hk).resolve_left hki)
  apply h d hh
  have he : ∑ k ∈ A, d k * v k = ∑ k ∈ A, c k * v k := by
    apply sum_congr rfl
    intro k hk
    have hki : k ≠ i := fun he => hi (he ▸ hk)
    simp [d,hki]
  rw [sum_insert hi,he,show d i = a by simp [d],← add_assoc]
  exact hd

theorem product_silent (hp : 0 < p) (hm : 0 < M) (F : ι → ℕ → ℝ) (μ : ι → ℝ)
    (hf : ∀ i, exactMean p M (v i) (F i) (μ i))
    (h : avoids p M v A t) :
    mode p (fun j => ((∏ i ∈ A, F i j : ℝ):ℂ)) t = 0 := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    have hn := h (fun _ => 0) (by simp)
    simpa using constant_zero hp t (by simpa using hn)
  | @insert i S hi ih =>
    let W := fun j => ((∏ k ∈ S, F k j : ℝ):ℂ)
    have hh := (hf i).silent W t (fun _ ha => ih (h.descend hi ha)) hm
    simp only [prod_insert hi,Complex.ofReal_mul]
    simpa only [W,mul_comm] using hh

theorem away.weighted {u : ℕ} (hp : 0 < p) (hm : 0 < M) (F : ι → ℕ → ℝ) (μ : ι → ℝ)
    (hf : ∀ i, exactMean p M (v i) (F i) (μ i)) (h : away p M L v A u) :
    freeAt p L (fun j => ((∏ i ∈ A, F i j : ℝ):ℂ)) u 0 := by
  intro n hn k hk hkn
  rw [zero_add]
  exact product_silent hp hm F μ hf
    (h ((n:ℤ)-k) (by omega) (by rw [abs_lt]; constructor <;> omega))

theorem prod_bounds {F : ι → ℝ} (h : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (S : Finset ι) :
    0 ≤ ∏ i ∈ S, F i ∧ (∏ i ∈ S, F i) ≤ 1 ∧
    1 - (∏ i ∈ S, F i) ≤ ∑ i ∈ S, (1-F i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hl,hu,hd⟩ := ih
    rw [prod_insert hi,sum_insert hi]
    refine ⟨mul_nonneg (h i).1 hl,(mul_le_of_le_one_left hl (h i).2).trans hu,?_⟩
    linarith only [hd,mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr hu)]

theorem prod_hit {F : ι → ℝ} (h : ∀ i, 0 ≤ F i ∧ F i ≤ 1) {i : ι} (hi : i ∈ A) :
    (∏ k ∈ A, F k) ≤ F i := by
  rw [← mul_prod_erase A F hi]
  exact mul_le_of_le_one_right (h i).1 (prod_bounds h _).2.1

theorem sum_weight {F : ι → ℕ → ℝ} (h : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    {m : ℝ} (ht : ∀ i ∈ A, ∑ j ∈ range p, F i j = p*(1-m)) :
    p*(1-A.card*m) ≤ ∑ j ∈ range p, ∏ i ∈ A, F i j := by
  have hh := sum_le_sum (s:=range p) (fun j _ => (prod_bounds (fun i => h i j) A).2.2)
  rw [sum_sub_distrib,sum_comm (s:=range p)] at hh
  have he : (∑ i ∈ A, ∑ j ∈ range p, (1-F i j)) = A.card*(p*m) := by
    calc
      _ = ∑ _i ∈ A, p*m := by
        apply sum_congr rfl
        intro i hi
        rw [sum_sub_distrib,ht i hi,sum_const,card_range,nsmul_eq_mul]
        ring
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [he,sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh]

end GB18.Mesh
