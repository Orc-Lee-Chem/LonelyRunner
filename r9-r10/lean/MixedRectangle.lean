import FibreCriterion

/-! Exact quadrature with separate bandwidths on two coordinates. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Classical
set_option maxHeartbeats 850000

variable {p M N : ℕ} {u v : ℤ}

def freeRect (p M N : ℕ) (u v : ℤ) :=
  ∀ a b : ℤ, |a| < M → |b| < N → (p:ℤ) ∣ a*u+b*v → a=0 ∧ b=0

theorem rect_two {f g : ℕ → ℝ} {μ ν : ℝ} (hp : 0 < p) (hm : 0 < M) (hn : 0 < N)
    (h : freeRect p M N u v) (hf : exactMean p M u f μ) (hg : exactMean p N v g ν) :
    ∑ j ∈ range p, f j * g j = (p:ℝ)*μ*ν := by
  have h₁ : freeAt p M (fun _ => 1) u 0 := by
    intro n hh k hk hkn
    apply constant_zero hp
    intro hd
    have := (h ((n:ℤ)-k) 0 (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) (by simpa using hd)).1
    omega
  have h₂ : freeAt p N (fun j => 1 * (f j:ℂ)) v 0 := by
    intro n hh k hk hkn
    apply hf.silent _ _ _ hm
    intro a ha
    apply constant_zero hp
    intro hd
    have := (h a ((n:ℤ)-k) ha (by rw [abs_lt]; omega)
      (by simpa only [zero_add,add_zero,add_comm] using hd)).2
    omega
  have he := hg _ _ h₂
  rw [hf _ _ h₁, mode_zero, mode_zero] at he
  apply Complex.ofReal_injective
  simpa only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,ofReal_sum,
    ofReal_mul,ofReal_natCast] using he

theorem rect_bound (hp : 0 < p) (hm : 2 ≤ M)
    (h : freeRect p M 400 1 v) {K : ℕ} (hk : 0 < K) (hk' : K < M)
    (x y : ℝ) {S : Finset ℕ} (hs : S ⊆ range p)
    (h₁ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p 1 x j-k ∧ loc p 1 x j-k ≤ (K:ℝ)/M)
    (h₂ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p v y j-k ∧ loc p v y j-k ≤ (40:ℝ)/400) :
    (S.card:ℝ) ≤ p*(41/400:ℝ)*((K+1:ℝ)/M) := by
  have ht (j) (_hj : j ∈ range p) : (if j ∈ S then (M:ℝ)^2*400^2 else 0) ≤
      major M K (loc p 1 x j)*major 400 40 (loc p v y j) := by
    split
    · rename_i he
      obtain ⟨r,hr₁,hr₂⟩ := h₁ j he
      obtain ⟨s,hs₁,hs₂⟩ := h₂ j he
      rw [← major_period M K _ (-r),← major_period 400 40 _ (-s),Int.cast_neg,Int.cast_neg]
      have h₃ : (400:ℝ)^2 ≤ major 400 40 (loc p v y j + -(s:ℝ)) := by
        have := major_inside (M:=400) (K:=40) (by decide) (by decide) (by decide)
          (x:=loc p v y j + -(s:ℝ)) (by linarith) (by push_cast; linarith)
        simpa using this
      exact mul_le_mul (major_inside hm hk' hk (by linarith) (by linarith))
        h₃ (sq_nonneg _) (major_nonneg _ _ _)
    · exact mul_nonneg (major_nonneg ..) (major_nonneg ..)
  have hc := sum_le_sum ht
  rw [sum_inter S hs,rect_two hp (by omega) (by decide) h
    (major_mean hm 1 p K x) (major_mean (by decide) v p 40 y)] at hc
  have hm₀ : (0:ℝ)<M := by positivity
  rw [← mul_div_assoc,le_div_iff₀ hm₀]
  apply le_of_mul_le_mul_left _ hm₀
  push_cast at hc
  linarith only [hc]

theorem rect_real (hp : 0 < p) (hm : 2 ≤ M) (h : freeRect p M 400 1 v)
    {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 1/10)
    (x y : ℝ) {S : Finset ℕ} (hs : S ⊆ range p)
    (h₁ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p 1 x j-k ∧ loc p 1 x j-k ≤ L)
    (h₂ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p v y j-k ∧ loc p v y j-k ≤ (40:ℝ)/400) :
    (S.card:ℝ) ≤ p*(41/400:ℝ)*(L+2/M) := by
  let K := ⌊M*L⌋₊+1
  have hm₀ : (0:ℝ)<M := by positivity
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hlow : L ≤ (K:ℝ)/M := by
    rw [le_div_iff₀ hm₀]
    unfold K
    push_cast
    linarith only [Nat.lt_floor_add_one (M*L)]
  have hup : (K:ℝ) ≤ M*L+1 := by
    unfold K
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hm₀.le hl)]
  have hkm : K < M := by
    have : (K:ℝ) < M := by
      linarith only [hup,hm',mul_le_mul_of_nonneg_left hl' hm₀.le]
    exact_mod_cast this
  apply le_trans (rect_bound hp hm h (show 0<K by unfold K; omega) hkm x y hs
    (fun j hj => by obtain ⟨k,hk,hk'⟩ := h₁ j hj; exact ⟨k,hk,hk'.trans hlow⟩) h₂)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hm₀]
  field_simp
  linarith only [hup]

end GB18.Mesh
